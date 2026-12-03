import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1_H2_R1


namespace W3ClawFreeLocal

open SimpleGraph Finset

/-!
Local structural theory for claw-free graphs in the `Erdos64` `H2` reduction:
1. `clawfree_deg_3_or_4`: every vertex has degree 3 or 4.
2. `clawfree_deg4_bowtie`: every degree-4 vertex is a bowtie center.
3. `clawfree_deg3_unique_tri`: every degree-3 vertex lies in a unique triangle and its
   non-triangle neighbor also has degree 3.
4. `clawfree_exists_deg3_and_deg4`: both degree-3 and degree-4 vertices exist.
5. `clawfree_no_c5_walk` and `clawfree_no_c5`: no 5-cycles exist.
6. `clawfree_cov_ge_3`: every non-triangle edge lies on a `(2^k + 1)`-cycle with `3 ≤ k`.
7. `clawfree_bowtie_order_ge_25`: every such graph has at least 25 vertices.
-/

section WalkHelpers

/-- Element `m` of `p.support` equals `p.getVert m`. -/
lemma walk_getElem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (m : ℕ) (hm : m < p.support.length) : p.support[m]'hm = p.getVert m := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simp only [Walk.support_nil, List.length_singleton] at hm; omega
    subst hm0; rfl
  | @cons a b c hab rest ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih k (by simp only [Walk.support_cons, List.length_cons] at hm; omega)

/-- Build a walk from an adjacency chain `a :: L` ending at `b`. -/
lemma exists_walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (a b : V),
      (L = [] → G.Adj a b) →
      (∀ (c : V) (cs : List V), L = c :: cs → G.Adj a c) →
      (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) →
      (∀ hne : L ≠ [], G.Adj (L.getLast hne) b) →
      ∃ p : G.Walk a b, p.length = L.length + 1 ∧ p.support = a :: (L ++ [b])
  | [], a, b, hnil, _, _, _ => ⟨Walk.cons (hnil rfl) Walk.nil, rfl, rfl⟩
  | c :: rest, a, b, _, hcons, hchain, hlast => by
    have h1 : G.Adj a c := hcons c rest rfl
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain rest c b
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c rest))
    exact ⟨Walk.cons h1 q, by simp [hqlen], by simp [hqsup]⟩

/-- Turn a nodup cyclic list `a :: rest` of length at least 3 into a simple cycle. -/
lemma exists_cycle_of_nodup_ring {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length) (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = rest.length + 1 := by
  cases rest with
  | nil => simp at hlen
  | cons c cs =>
    have h1 : G.Adj a c := hfirst (List.cons_ne_nil c cs)
    obtain ⟨q, hqlen, hqsup⟩ := exists_walk_of_chain cs c a
      (fun h => by subst h; exact hlast (List.cons_ne_nil c []))
      (fun d ds h => by subst h; exact hchain 0 (by simp))
      (fun i hi => hchain (i + 1) (by simpa using hi))
      (fun hne => by simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil c cs))
    have hcs1 : 1 ≤ cs.length := by simp only [List.length_cons] at hlen; omega
    refine ⟨a, Walk.cons h1 q, ?_, by simp [hqlen]⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [hqlen]; omega⟩
    rw [Walk.isPath_def]
    have htail : (Walk.cons h1 q).tail.support = q.support := by simp
    rw [htail, hqsup]
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hcons : c :: (cs ++ [a]) = (c :: cs) ++ [a] := rfl
    rw [hcons, List.nodup_append]
    refine ⟨hrest_nd, List.nodup_singleton a, fun x hx y hy eq => ?_⟩
    rw [List.mem_singleton.mp hy] at eq
    exact ha_not (eq ▸ hx)

/-- On any simple cycle `c`, `i ↦ c.getVert i` is injective on `{0, ..., c.length - 1}`. -/
lemma cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hc : c.IsCycle) {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hab : c.getVert a = c.getVert b) : a = b := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    have := c.length_support; simp [List.length_tail, this]
  have hget : ∀ m (hm : m < c.length), c.support.tail[m]'(by omega) = c.getVert (m + 1) := by
    intro m hm
    have hsup : c.support[m + 1]'(by rw [c.length_support]; omega) = c.getVert (m + 1) :=
      walk_getElem_support c (m + 1) (by rw [c.length_support]; omega)
    rw [List.getElem_tail, hsup]
  have hinj_tail : ∀ i j (hi : i < c.length) (hj : j < c.length),
      c.support.tail[i]'(by omega) = c.support.tail[j]'(by omega) → i = j := by
    intro i j hi hj heq
    have := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
    exact congrArg Fin.val this
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · exfalso
      have h1' : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have h2' : c.support.tail[c.length - 1]'(by omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have heq' : c.support.tail[b - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
        rw [h1', h2', c.getVert_length, ← hab, c.getVert_zero]
      have := hinj_tail (b - 1) (c.length - 1) (by omega) (by omega) heq'
      omega
  · by_cases hb0 : b = 0
    · subst hb0
      exfalso
      have h1' : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[c.length - 1]'(by omega) = c.getVert c.length := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ c.length)]
      have heq' : c.support.tail[a - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
        rw [h1', h2', c.getVert_length, hab, c.getVert_zero]
      have := hinj_tail (a - 1) (c.length - 1) (by omega) (by omega) heq'
      omega
    · have h1' : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget (a - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h2' : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget (b - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have heq' : c.support.tail[a - 1]'(by omega) = c.support.tail[b - 1]'(by omega) := by
        rw [h1', h2', hab]
      have := hinj_tail (a - 1) (b - 1) (by omega) (by omega) heq'
      omega

/-- Cyclic adjacency along any simple cycle `c` of positive length. -/
lemma cycle_adj_mod {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hpos : 0 < c.length) (k : ℕ) :
    G.Adj (c.getVert (k % c.length)) (c.getVert ((k + 1) % c.length)) := by
  have hlt : k % c.length < c.length := Nat.mod_lt k hpos
  have hadj := c.adj_getVert_succ hlt
  have haddmod : (k + 1) % c.length = (k % c.length + 1) % c.length := by
    rw [Nat.add_mod, Nat.add_mod (k % c.length), Nat.mod_mod]
    simp
  by_cases hlast : k % c.length + 1 = c.length
  · have hmod : (k + 1) % c.length = 0 := by rw [haddmod, hlast, Nat.mod_self]
    rw [hmod, c.getVert_zero]
    rwa [hlast, c.getVert_length] at hadj
  · have hmod : (k + 1) % c.length = k % c.length + 1 := by
      rw [haddmod, Nat.mod_eq_of_lt (by omega)]
    rwa [hmod]

/-- Shortcutting a 2-step chord on a simple cycle of length at least 4 yields a cycle of length `L - 1`. -/
lemma cycle_shortcut_of_chord {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
    (hc : c.IsCycle) (hL4 : 4 ≤ c.length)
    (i : ℕ) (hi : i < c.length)
    (hchord : G.Adj (c.getVert i) (c.getVert ((i + 2) % c.length))) :
    ∃ (u : V) (c' : G.Walk u u), c'.IsCycle ∧ c'.length = c.length - 1 := by
  let L := c.length
  let f : ℕ → V := fun j => c.getVert ((i + j) % L)
  have hf_inj : ∀ j₁ j₂, j₁ < L → j₂ < L → f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hmod := cycle_getVert_inj c hc (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    by_cases h1 : i + j₁ < L
    · rw [Nat.mod_eq_of_lt h1] at hmod
      by_cases h2 : i + j₂ < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have : (i + j₂) % L = i + j₂ - L := by
          conv_lhs => rw [show i + j₂ = (i + j₂ - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod; omega
    · have h1' : (i + j₁) % L = i + j₁ - L := by
        conv_lhs => rw [show i + j₁ = (i + j₁ - L) + L by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1'] at hmod
      by_cases h2 : i + j₂ < L
      · rw [Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2' : (i + j₂) % L = i + j₂ - L := by
          conv_lhs => rw [show i + j₂ = (i + j₂ - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2'] at hmod; omega
  let rest : List V := List.ofFn (fun t : Fin (L - 2) => f (t.val + 2))
  have hrest_len : rest.length = L - 2 := List.length_ofFn
  have hnd : (f 0 :: rest).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨t, ht⟩ := hmem
      have := hf_inj (t.val + 2) 0 (by omega) (by omega) ht
      omega
    · rw [List.nodup_ofFn]
      intro t₁ t₂ ht
      have := hf_inj (t₁.val + 2) (t₂.val + 2) (by omega) (by omega) ht
      exact Fin.ext (by omega)
  have hfirst : ∀ hne : rest ≠ [], G.Adj (f 0) (rest.head hne) := by
    intro hne
    have hhd : rest.head hne = f 2 := by
      rw [List.head_eq_getElem]
      simp [rest]
    rw [hhd]
    have h0 : f 0 = c.getVert i := by
      change c.getVert ((i + 0) % L) = c.getVert i
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    rw [h0]
    exact hchord
  have hchain : ∀ k (hk : k + 1 < rest.length), G.Adj rest[k] rest[k + 1] := by
    intro k hk
    have h1 : rest[k] = f (k + 2) := by simp [rest]
    have h2 : rest[k + 1] = f (k + 3) := by simp [rest]
    rw [h1, h2]
    have hstep := cycle_adj_mod c (by omega) (i + k + 2)
    simpa [f, Nat.add_assoc] using hstep
  have hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) (f 0) := by
    intro hne
    have hgl : rest.getLast hne = f (L - 1) := by
      rw [List.getLast_eq_getElem]
      simp only [rest, List.length_ofFn, List.getElem_ofFn]
      congr 1; omega
    rw [hgl]
    have hstep := cycle_adj_mod c (by omega) (i + L - 1)
    have h1 : (i + L - 1) % L = (i + (L - 1)) % L := by congr 1; omega
    have h2 : (i + L - 1 + 1) % L = (i + 0) % L := by
      have : i + L - 1 + 1 = i + L := by omega
      rw [this, Nat.add_mod_right, Nat.add_zero]
    rw [h1, h2] at hstep
    exact hstep
  obtain ⟨u, c', hc', hlen'⟩ := exists_cycle_of_nodup_ring (by omega : 2 ≤ rest.length) hnd hfirst hchain hlast
  exact ⟨u, c', hc', by omega⟩

/-- Fixed-point-free involution on a `Finset` implies even cardinality. -/
lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : α → α) (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x)
    (hne : ∀ x ∈ S, σ x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · rw [← hn, hE, Finset.card_empty]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hy : σ x ∈ S := hmem x hx
      have hxy : σ x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (σ x)
      have hcard' : S'.card + 2 = S.card := by
        have h1 : σ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have hc1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have hc2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hsub : ∀ z ∈ S', z ∈ S := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hmem' : ∀ z ∈ S', σ z ∈ S' := by
        intro z hz
        have hzS := hsub z hz
        have hzy : z ≠ σ x := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hzS⟩⟩
        · intro h; apply hzx; rw [← hinv z hzS, h, hinv x hx]
        · intro h; apply hzy; rw [← hinv z hzS, h]
      have hev' : Even S'.card := ih S'.card (by omega) S' hmem'
        (fun z hz => hinv z (hsub z hz)) (fun z hz => hne z (hsub z hz)) rfl
      obtain ⟨m, hm⟩ := hev'
      exact ⟨m + 1, by omega⟩

/-- Every edge of a 3-cycle has a common neighbor. -/
lemma mem_edges_cycle_len_three_common_neighbor {V : Type*} {G : SimpleGraph V}
    {w a b : V} (c : G.Walk w w) (hlen : c.length = 3) (he : s(a, b) ∈ c.edges) :
    ∃ t : V, G.Adj a t ∧ G.Adj t b := by
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ y _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ z _ h3 c3 =>
        cases c3 with
        | nil =>
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨y, h3.symm, h2.symm⟩
            · exact ⟨y, h2, h3⟩
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨w, h1.symm, h3.symm⟩
            · exact ⟨w, h3, h1⟩
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨x, h2.symm, h1.symm⟩
            · exact ⟨x, h1, h2⟩
        | cons _ _ => simp at hlen

/-- Explicit 5-cycle contradiction helper. -/
lemma no_c5_of_five {V : Type*} {G : SimpleGraph V}
    (noC5 : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 5)
    {x0 x1 x2 x3 x4 : V}
    (hnd : ([x0, x1, x2, x3, x4] : List V).Nodup)
    (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3)
    (e34 : G.Adj x3 x4) (e40 : G.Adj x4 x0) : False := by
  obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G)
    (a := x0) (rest := [x1, x2, x3, x4])
    (by simp) hnd (by simp [e01])
    (fun i hi => by
      have hi3 : i < 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
      interval_cases i <;> simp [e12, e23, e34])
    (by simp [e40])
  exact noC5 w cy hcy (by simpa using hlen)

/-- Explicit 8-cycle contradiction helper. -/
lemma no_c8_of_eight {V : Type*} {G : SimpleGraph V}
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {x0 x1 x2 x3 x4 x5 x6 x7 : V}
    (hnd : ([x0, x1, x2, x3, x4, x5, x6, x7] : List V).Nodup)
    (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
    (e45 : G.Adj x4 x5) (e56 : G.Adj x5 x6) (e67 : G.Adj x6 x7) (e70 : G.Adj x7 x0) : False := by
  obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G)
    (a := x0) (rest := [x1, x2, x3, x4, x5, x6, x7])
    (by simp) hnd (by simp [e01])
    (fun i hi => by
      have hi6 : i < 6 := by simp only [List.length_cons, List.length_nil] at hi; omega
      interval_cases i <;> simp [e12, e23, e34, e45, e56, e67])
    (by simp [e70])
  exact hnopow ⟨3, w, cy, by omega, hcy, by simpa using hlen⟩

end WalkHelpers

section LocalStructure

/-- In a `C4`-free graph, the neighborhood of any vertex has maximum degree at most 1. -/
lemma clawfree_neighbor_adj_unique {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    {v x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z :=
  hc4 v x y z hvx.ne hvy hxy hvz hxz

/-- Theorem 1: Every vertex in a `C4`-free, claw-free graph with `minDegree ≥ 3` has degree 3 or 4. -/
theorem clawfree_deg_3_or_4 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    ∀ v : V, G.degree v = 3 ∨ G.degree v = 4 := by
  let _ : DecidableEq V := Classical.decEq V
  intro v
  have hge3 : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  have hle4 : G.degree v ≤ 4 := by
    by_contra hgt4
    have hge5 : 5 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    let N : Finset V := G.neighborFinset v
    have hN5 : 5 ≤ N.card := hge5
    have hball : ∀ x ∈ N, (N.filter (fun y => y = x ∨ G.Adj x y)).card ≤ 2 := by
      intro x hx
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hex : ∃ x' ∈ N, G.Adj x x'
      · obtain ⟨x', hx'N, hxx'⟩ := hex
        have hvx' : G.Adj v x' := (G.mem_neighborFinset v x').mp hx'N
        have hsub : N.filter (fun y => y = x ∨ G.Adj x y) ⊆ ({x, x'} : Finset V) := by
          intro y hy
          obtain ⟨hyN, hyx | hxy⟩ := Finset.mem_filter.mp hy
          · simp [hyx]
          · have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hyN
            have heq : y = x' := clawfree_neighbor_adj_unique hc4 hvx hvy hvx' hxy hxx'
            simp [heq]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · have hsub : N.filter (fun y => y = x ∨ G.Adj x y) ⊆ ({x} : Finset V) := by
          intro y hy
          obtain ⟨hyN, hyx | hxy⟩ := Finset.mem_filter.mp hy
          · simp [hyx]
          · exact (hex ⟨y, hyN, hxy⟩).elim
        exact (Finset.card_le_card hsub).trans (by simp)
    obtain ⟨a, haN⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
    let A : Finset V := N.filter (fun y => y = a ∨ G.Adj a y)
    have hA_le : A.card ≤ 2 := hball a haN
    have hNA_pos : 0 < (N \ A).card := by
      have := Finset.card_sdiff_add_card_inter N A
      have hle : (N ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨b, hbNA⟩ := Finset.card_pos.mp hNA_pos
    have hbN : b ∈ N := (Finset.mem_sdiff.mp hbNA).1
    have hbnotA : b ∉ A := (Finset.mem_sdiff.mp hbNA).2
    have hba : b ≠ a := fun h => hbnotA (Finset.mem_filter.mpr ⟨hbN, Or.inl h⟩)
    have hnab : ¬ G.Adj a b := fun h => hbnotA (Finset.mem_filter.mpr ⟨hbN, Or.inr h⟩)
    let B : Finset V := N.filter (fun y => y = b ∨ G.Adj b y)
    have hB_le : B.card ≤ 2 := hball b hbN
    have hNAB_pos : 0 < (N \ (A ∪ B)).card := by
      have h1 := Finset.card_sdiff_add_card_inter N (A ∪ B)
      have h2 : (N ∩ (A ∪ B)).card ≤ (A ∪ B).card := Finset.card_le_card Finset.inter_subset_right
      have h3 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      omega
    obtain ⟨c, hcNAB⟩ := Finset.card_pos.mp hNAB_pos
    have hcN : c ∈ N := (Finset.mem_sdiff.mp hcNAB).1
    have hcnotAB : c ∉ A ∪ B := (Finset.mem_sdiff.mp hcNAB).2
    have hcnotA : c ∉ A := fun h => hcnotAB (Finset.mem_union_left B h)
    have hcnotB : c ∉ B := fun h => hcnotAB (Finset.mem_union_right A h)
    have hca : c ≠ a := fun h => hcnotA (Finset.mem_filter.mpr ⟨hcN, Or.inl h⟩)
    have hnac : ¬ G.Adj a c := fun h => hcnotA (Finset.mem_filter.mpr ⟨hcN, Or.inr h⟩)
    have hcb : c ≠ b := fun h => hcnotB (Finset.mem_filter.mpr ⟨hcN, Or.inl h⟩)
    have hnbc : ¬ G.Adj b c := fun h => hcnotB (Finset.mem_filter.mpr ⟨hcN, Or.inr h⟩)
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp haN
    have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hbN
    have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp hcN
    rcases hcf v a b c hva hvb hvc hba.symm hcb.symm hca.symm with h | h | h
    · exact hnab h
    · exact hnbc h
    · exact hnac h
  omega

/-- Theorem 3: Every degree-4 vertex in a `C4`-free, claw-free graph is the center of a bowtie (`2K₂`). -/
theorem clawfree_deg4_bowtie {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d) := by
  let _ : DecidableEq V := Classical.decEq V
  intro v hdeg
  have hcard : (G.neighborFinset v).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hcard1 : ((G.neighborFinset v).erase x1).card = 3 := by
    rw [Finset.card_erase_of_mem hx1, hcard]
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase x1).card)
  have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
  have hx2N : x2 ∈ G.neighborFinset v := (Finset.mem_erase.mp hx2).2
  have hcard2 : (((G.neighborFinset v).erase x1).erase x2).card = 2 := by
    rw [Finset.card_erase_of_mem hx2, hcard1]
  obtain ⟨x3, hx3⟩ := Finset.card_pos.mp
    (by omega : 0 < (((G.neighborFinset v).erase x1).erase x2).card)
  have hx32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3).1
  have hx31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).1
  have hx3N : x3 ∈ G.neighborFinset v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).2
  have hcard3 : ((((G.neighborFinset v).erase x1).erase x2).erase x3).card = 1 := by
    rw [Finset.card_erase_of_mem hx3, hcard2]
  obtain ⟨x4, hx4eq⟩ := Finset.card_eq_one.mp hcard3
  have hx4mem : x4 ∈ (((G.neighborFinset v).erase x1).erase x2).erase x3 := by
    rw [hx4eq]; exact Finset.mem_singleton_self x4
  have hx43 : x4 ≠ x3 := (Finset.mem_erase.mp hx4mem).1
  have hx42 : x4 ≠ x2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx4mem).2).1
  have hx41 : x4 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx4mem).2).2).1
  have hx4N : x4 ∈ G.neighborFinset v :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx4mem).2).2).2
  have hv1 : G.Adj v x1 := (G.mem_neighborFinset v x1).mp hx1
  have hv2 : G.Adj v x2 := (G.mem_neighborFinset v x2).mp hx2N
  have hv3 : G.Adj v x3 := (G.mem_neighborFinset v x3).mp hx3N
  have hv4 : G.Adj v x4 := (G.mem_neighborFinset v x4).mp hx4N
  have hcov_N : ∀ w, G.Adj v w → w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4 := by
    intro w hvw
    by_cases h1 : w = x1
    · exact Or.inl h1
    · by_cases h2 : w = x2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : w = x3
        · exact Or.inr (Or.inr (Or.inl h3))
        · right; right; right
          have hmem : w ∈ ({x4} : Finset V) := by
            rw [← hx4eq]
            exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
              ⟨h1, (G.mem_neighborFinset v w).mpr hvw⟩⟩⟩
          exact Finset.mem_singleton.mp hmem
  have mk : ∀ a b c d : V,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d →
      (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d) →
      G.Adj a b →
      ∃ a' b' c' d' : V,
        a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' ∧
        G.Adj v a' ∧ G.Adj v b' ∧ G.Adj v c' ∧ G.Adj v d' ∧
        G.Adj a' b' ∧ G.Adj c' d' ∧
        ¬ G.Adj a' c' ∧ ¬ G.Adj a' d' ∧ ¬ G.Adj b' c' ∧ ¬ G.Adj b' d' ∧
        (∀ w, G.Adj v w → w = a' ∨ w = b' ∨ w = c' ∨ w = d') := by
    intro a b c d hab hac had hbc hbd hcd hva hvb hvc hvd hall hadj_ab
    have hnac : ¬ G.Adj a c := fun h => hbc (clawfree_neighbor_adj_unique hc4 hva hvb hvc hadj_ab h)
    have hnad : ¬ G.Adj a d := fun h => hbd (clawfree_neighbor_adj_unique hc4 hva hvb hvd hadj_ab h)
    have hnbc : ¬ G.Adj b c := fun h => hac (clawfree_neighbor_adj_unique hc4 hvb hva hvc hadj_ab.symm h)
    have hnbd : ¬ G.Adj b d := fun h => had (clawfree_neighbor_adj_unique hc4 hvb hva hvd hadj_ab.symm h)
    have hadj_cd : G.Adj c d := by
      rcases hcf v a c d hva hvc hvd hac hcd had with h | h | h
      · exact (hnac h).elim
      · exact h
      · exact (hnad h).elim
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hva, hvb, hvc, hvd,
      hadj_ab, hadj_cd, hnac, hnad, hnbc, hnbd, hall⟩
  rcases hcf v x1 x2 x3 hv1 hv2 hv3 hx21.symm hx32.symm hx31.symm with h12 | h23 | h13
  · exact mk x1 x2 x3 x4 hx21.symm hx31.symm hx41.symm hx32.symm hx42.symm hx43.symm
      hv1 hv2 hv3 hv4 hcov_N h12
  · exact mk x2 x3 x1 x4 hx32.symm hx21 hx42.symm hx31 hx43.symm hx41.symm
      hv2 hv3 hv1 hv4 (fun w hw => by rcases hcov_N w hw with rfl | rfl | rfl | rfl <;> tauto) h23
  · exact mk x1 x3 x2 x4 hx31.symm hx21.symm hx41.symm hx32 hx43.symm hx42.symm
      hv1 hv3 hv2 hv4 (fun w hw => by rcases hcov_N w hw with rfl | rfl | rfl | rfl <;> tauto) h13

/-- Theorem 2: Every degree-3 vertex lies in a unique triangle `{v, a, b}` plus a non-triangle
neighbor `u` which also has degree 3. -/
theorem clawfree_deg3_unique_tri {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    ∀ v : V, G.degree v = 3 →
      ∃ a b u : V,
        a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧
        G.degree u = 3 := by
  let _ : DecidableEq V := Classical.decEq V
  intro v hdeg
  have hcard : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hcard1 : ((G.neighborFinset v).erase x1).card = 2 := by
    rw [Finset.card_erase_of_mem hx1, hcard]
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase x1).card)
  have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
  have hx2N : x2 ∈ G.neighborFinset v := (Finset.mem_erase.mp hx2).2
  have hcard2 : (((G.neighborFinset v).erase x1).erase x2).card = 1 := by
    rw [Finset.card_erase_of_mem hx2, hcard1]
  obtain ⟨x3, hx3eq⟩ := Finset.card_eq_one.mp hcard2
  have hx3mem : x3 ∈ ((G.neighborFinset v).erase x1).erase x2 := by
    rw [hx3eq]; exact Finset.mem_singleton_self x3
  have hx32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3mem).1
  have hx31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3mem).2).1
  have hx3N : x3 ∈ G.neighborFinset v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3mem).2).2
  have hv1 : G.Adj v x1 := (G.mem_neighborFinset v x1).mp hx1
  have hv2 : G.Adj v x2 := (G.mem_neighborFinset v x2).mp hx2N
  have hv3 : G.Adj v x3 := (G.mem_neighborFinset v x3).mp hx3N
  have hcov_N : ∀ w, G.Adj v w → w = x1 ∨ w = x2 ∨ w = x3 := by
    intro w hvw
    by_cases h1 : w = x1
    · exact Or.inl h1
    · by_cases h2 : w = x2
      · exact Or.inr (Or.inl h2)
      · right; right
        have hmem : w ∈ ({x3} : Finset V) := by
          rw [← hx3eq]
          exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
            ⟨h1, (G.mem_neighborFinset v w).mpr hvw⟩⟩
        exact Finset.mem_singleton.mp hmem
  have mk : ∀ a b u : V,
      a ≠ b → u ≠ a → u ≠ b →
      G.Adj v a → G.Adj v b → G.Adj v u →
      (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) →
      G.Adj a b →
      ∃ a' b' u' : V,
        a' ≠ b' ∧ u' ≠ a' ∧ u' ≠ b' ∧
        G.Adj v a' ∧ G.Adj v b' ∧ G.Adj a' b' ∧ G.Adj v u' ∧
        (∀ w, G.Adj v w → w = a' ∨ w = b' ∨ w = u') ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u' t)) ∧
        G.degree u' = 3 := by
    intro a b u hab hua hub hva hvb hvu hall hadj_ab
    have hnontri_vu : ∀ t, ¬ (G.Adj v t ∧ G.Adj u t) := by
      rintro t ⟨hvt, hut⟩
      rcases hall t hvt with rfl | rfl | rfl
      · exact hub (clawfree_neighbor_adj_unique hc4 hva hvu hvb hut.symm hadj_ab)
      · exact hua (clawfree_neighbor_adj_unique hc4 hvb hvu hva hut.symm hadj_ab.symm)
      · exact hut.ne rfl
    have hdegu : G.degree u = 3 := by
      rcases clawfree_deg_3_or_4 hmin hc4 hcf u with h3 | h4
      · exact h3
      · exfalso
        obtain ⟨a1, b1, c1, d1, _, _, _, _, _, _, hua1, hub1, huc1, hud1, ha1b1, hc1d1,
          _, _, _, _, hallu⟩ := clawfree_deg4_bowtie hc4 hcf u h4
        rcases hallu v hvu.symm with rfl | rfl | rfl | rfl
        · exact hnontri_vu b1 ⟨ha1b1, hub1⟩
        · exact hnontri_vu a1 ⟨ha1b1.symm, hua1⟩
        · exact hnontri_vu d1 ⟨hc1d1, hud1⟩
        · exact hnontri_vu c1 ⟨hc1d1.symm, huc1⟩
    exact ⟨a, b, u, hab, hua, hub, hva, hvb, hadj_ab, hvu, hall, hnontri_vu, hdegu⟩
  rcases hcf v x1 x2 x3 hv1 hv2 hv3 hx21.symm hx32.symm hx31.symm with h12 | h23 | h13
  · exact mk x1 x2 x3 hx21.symm hx31 hx32 hv1 hv2 hv3 hcov_N h12
  · exact mk x2 x3 x1 hx32.symm hx21.symm hx31.symm hv2 hv3 hv1
      (fun w hw => by rcases hcov_N w hw with rfl | rfl | rfl <;> tauto) h23
  · exact mk x1 x3 x2 hx31.symm hx21 hx32.symm hv1 hv3 hv2
      (fun w hw => by rcases hcov_N w hw with rfl | rfl | rfl <;> tauto) h13


end LocalStructure

end W3ClawFreeLocal


namespace W3ClawFreeNoC5

open scoped Classical

private lemma mk_c4 {V : Type} (G : SimpleGraph V)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) : False := by
  let w : G.Walk a a := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
  have hcyc : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  exact hno4 a w hcyc rfl

private lemma mk_c8 {V : Type} (G : SimpleGraph V)
    (hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8)
    {x0 x1 x2 x3 x4 x5 x6 x7 : V}
    (hnd : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup)
    (e0 : G.Adj x0 x1) (e1 : G.Adj x1 x2) (e2 : G.Adj x2 x3) (e3 : G.Adj x3 x4)
    (e4 : G.Adj x4 x5) (e5 : G.Adj x5 x6) (e6 : G.Adj x6 x7) (e7 : G.Adj x7 x0) : False := by
  let w : G.Walk x0 x0 :=
    .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))
  have hp :
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧ x0 ≠ x6 ∧ x0 ≠ x7 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧ x1 ≠ x6 ∧ x1 ≠ x7 ∧
      x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x2 ≠ x7 ∧
      x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧ x3 ≠ x7 ∧
      x4 ≠ x5 ∧ x4 ≠ x6 ∧ x4 ≠ x7 ∧
      x5 ≠ x6 ∧ x5 ≠ x7 ∧ x6 ≠ x7 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2.1, hnd.1.2.2.2.2.2.1, hnd.1.2.2.2.2.2.2,
      hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2.1, hnd.2.1.2.2.2.1, hnd.2.1.2.2.2.2.1, hnd.2.1.2.2.2.2.2,
      hnd.2.2.1.1, hnd.2.2.1.2.1, hnd.2.2.1.2.2.1, hnd.2.2.1.2.2.2.1, hnd.2.2.1.2.2.2.2,
      hnd.2.2.2.1.1, hnd.2.2.2.1.2.1, hnd.2.2.2.1.2.2.1, hnd.2.2.2.1.2.2.2,
      hnd.2.2.2.2.1.1, hnd.2.2.2.2.1.2.1, hnd.2.2.2.2.1.2.2,
      hnd.2.2.2.2.2.1.1, hnd.2.2.2.2.2.1.2, hnd.2.2.2.2.2.2⟩
  have hcyc : w.IsCycle := by
    obtain ⟨h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17,
      h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67⟩ := hp
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      refine ⟨⟨by simp [h02, h12], by simp [h02, h03, h12, h13], by simp [h03, h04, h13, h14],
          by simp [h04, h05, h14, h15], by simp [h05, h06, h15, h16], by simp [h06, h07, h16, h17],
          by simp [h07, h17]⟩,
        ⟨by simp [h13, h23], by simp [h13, h14, h23, h24], by simp [h14, h15, h24, h25],
          by simp [h15, h16, h25, h26], by simp [h16, h17, h26, h27], by simp [h17, h01.symm]⟩,
        ⟨by simp [h24, h34], by simp [h24, h25, h34, h35], by simp [h25, h26, h35, h36],
          by simp [h26, h27, h36, h37], by simp [h27, h02.symm, h37, h03.symm]⟩,
        ⟨by simp [h35, h45], by simp [h35, h36, h45, h46], by simp [h36, h37, h46, h47],
          by simp [h37, h03.symm, h47, h04.symm]⟩,
        ⟨by simp [h46, h56], by simp [h46, h47, h56, h57], by simp [h47, h04.symm, h57, h05.symm]⟩,
        ⟨by simp [h57, h67], by simp [h57, h05.symm, h67, h06.symm]⟩,
        by simp [h06.symm, h07.symm]⟩
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h12, h13, h14, h15, h16, h17, h01.symm⟩,
        ⟨h23, h24, h25, h26, h27, h02.symm⟩,
        ⟨h34, h35, h36, h37, h03.symm⟩,
        ⟨h45, h46, h47, h04.symm⟩,
        ⟨h56, h57, h05.symm⟩,
        ⟨h67, h06.symm⟩, h07.symm⟩
  exact hno8 x0 w hcyc rfl

private lemma no_two_consec_U {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    (∃ t : V, G.Adj a t ∧ G.Adj b t) ∨ (∃ t : V, G.Adj b t ∧ G.Adj c t) := by
  have hge3 : 3 ≤ (G.neighborFinset b).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree b)
  have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact h ▸ (G.mem_neighborFinset b a).mpr hab.symm
    · exact h ▸ (G.mem_neighborFinset b c).mpr hbc
  have hpos : 0 < (G.neighborFinset b \ {a, c}).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hac]; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨htN, htnac⟩ := Finset.mem_sdiff.mp ht
  have hbt : G.Adj b t := (G.mem_neighborFinset b t).mp htN
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htnac
  rcases hcf b a c t hab.symm hbc hbt hac (Ne.symm htnac.2) (Ne.symm htnac.1) with h | h | h
  · exact (hnac h).elim
  · exact Or.inr ⟨t, hbt, h⟩
  · exact Or.inl ⟨t, h, hbt⟩

/-- Every claw-free `{C4, C8}`-free graph with `3 ≤ G.minDegree` is `C5`-free! -/
theorem clawfree_no_c5 {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8)
    (v : V) (c : G.Walk v v) (hc : c.IsCycle) : c.length ≠ 5 := by
  intro hlen
  let v0 := c.getVert 0
  let v1 := c.getVert 1
  let v2 := c.getVert 2
  let v3 := c.getVert 3
  let v4 := c.getVert 4
  have he01 : G.Adj v0 v1 := c.adj_getVert_succ (i := 0) (by omega)
  have he12 : G.Adj v1 v2 := c.adj_getVert_succ (i := 1) (by omega)
  have he23 : G.Adj v2 v3 := c.adj_getVert_succ (i := 2) (by omega)
  have he34 : G.Adj v3 v4 := c.adj_getVert_succ (i := 3) (by omega)
  have he40 : G.Adj v4 v0 := by
    have := c.adj_getVert_succ (i := 4) (by omega)
    have h5 : c.getVert 5 = v0 := by
      dsimp only [v0]; rw [← hlen, c.getVert_length, c.getVert_zero]
    rwa [h5] at this
  have hne_ij : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → c.getVert i ≠ c.getVert j := by
    intro i j hi hj hij heq
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hget : ∀ t (ht : t < 5), c.support.tail[t]'(by simp; omega) = c.getVert (t + 1) := by
      intro t ht; rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    have h50 : c.getVert 5 = c.getVert 0 := by rw [← hlen, c.getVert_length, c.getVert_zero]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : c.support.tail[4]'(by simp; omega) = c.support.tail[j - 1]'(by simp; omega) := by
        rw [hget 4 (by omega), hget (j - 1) (by omega), show j - 1 + 1 = j by omega]
        exact h50.trans heq
      have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
    · by_cases hj0 : j = 0
      · subst hj0
        have h1 : c.support.tail[i - 1]'(by simp; omega) = c.support.tail[4]'(by simp; omega) := by
          rw [hget (i - 1) (by omega), hget 4 (by omega), show i - 1 + 1 = i by omega]
          exact heq.trans h50.symm
        have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
      · have h1 : c.support.tail[i - 1]'(by simp; omega) = c.support.tail[j - 1]'(by simp; omega) := by
          rw [hget (i - 1) (by omega), hget (j - 1) (by omega), show i - 1 + 1 = i by omega,
            show j - 1 + 1 = j by omega]
          exact heq
        have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
  -- Helper: any chordless 5-cycle with 3 triangle edges (either 0,1,2 or 0,1,3) yields a C8!
  have hkill : ∀ (a0 a1 a2 a3 a4 : V),
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 →
      a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a0 →
      (∃ t0, G.Adj a0 t0 ∧ G.Adj a1 t0) →
      (∃ t1, G.Adj a1 t1 ∧ G.Adj a2 t1) →
      ((∃ t2, G.Adj a2 t2 ∧ G.Adj a3 t2) ∨ (∃ t3, G.Adj a3 t3 ∧ G.Adj a4 t3)) → False := by
    intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      e01 e12 e23 e34 e40 ⟨t0, h0t0, h1t0⟩ ⟨t1, h1t1, h2t1⟩ hthird
    have hnc02 : ¬ G.Adj a0 a2 := fun h => mk_c4 G hno4 h02 h03 h04 h23 h24 h34 h e23 e34 e40
    have hnc03 : ¬ G.Adj a0 a3 := fun h => mk_c4 G hno4 h01 h02 h03 h12 h13 h23 e01 e12 e23 h.symm
    have hnc13 : ¬ G.Adj a1 a3 := fun h => mk_c4 G hno4 h13 h14 h01.symm h34 h03.symm h04.symm h e34 e40 e01
    have hnc14 : ¬ G.Adj a1 a4 := fun h => mk_c4 G hno4 h12 h13 h14 h23 h24 h34 e12 e23 e34 h.symm
    have hnc24 : ¬ G.Adj a2 a4 := fun h => mk_c4 G hno4 h24 h02.symm h12.symm h04.symm h14.symm h01 h e40 e01 e12
    have ht0_out : t0 ≠ a0 ∧ t0 ≠ a1 ∧ t0 ≠ a2 ∧ t0 ≠ a3 ∧ t0 ≠ a4 :=
      ⟨h0t0.ne.symm, h1t0.ne.symm, fun h => hnc02 (h ▸ h0t0), fun h => hnc03 (h ▸ h0t0), fun h => hnc14 (h ▸ h1t0)⟩
    have ht1_out : t1 ≠ a0 ∧ t1 ≠ a1 ∧ t1 ≠ a2 ∧ t1 ≠ a3 ∧ t1 ≠ a4 :=
      ⟨fun h => hnc02 (h ▸ h2t1).symm, h1t1.ne.symm, h2t1.ne.symm, fun h => hnc13 (h ▸ h1t1), fun h => hnc24 (h ▸ h2t1)⟩
    have ht01 : t0 ≠ t1 := fun h =>
      mk_c4 G hno4 ht0_out.1.symm h02 h01 ht0_out.2.2.1 ht0_out.2.1 h12.symm h0t0 (h ▸ h2t1.symm) e12.symm e01.symm
    rcases hthird with ⟨t2, h2t2, h3t2⟩ | ⟨t3, h3t3, h4t3⟩
    · have ht2_out : t2 ≠ a0 ∧ t2 ≠ a1 ∧ t2 ≠ a2 ∧ t2 ≠ a3 ∧ t2 ≠ a4 :=
        ⟨fun h => hnc02 (h ▸ h2t2).symm, fun h => hnc13 (h ▸ h3t2).symm, h2t2.ne.symm, h3t2.ne.symm, fun h => hnc24 (h ▸ h2t2)⟩
      have ht12 : t1 ≠ t2 := fun h =>
        mk_c4 G hno4 ht1_out.2.1.symm h13 h12 ht1_out.2.2.2.1 ht1_out.2.2.1 h23.symm h1t1 (h ▸ h3t2.symm) e23.symm e12.symm
      have ht02 : t0 ≠ t2 := fun h =>
        mk_c4 G hno4 ht0_out.1.symm h02 h01 ht0_out.2.2.1 ht0_out.2.1 h12.symm h0t0 (h ▸ h2t2.symm) e12.symm e01.symm
      have hnd : [a0, t0, a1, t1, a2, t2, a3, a4].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ht0_out.1.symm, h01, ht1_out.1.symm, h02, ht2_out.1.symm, h03, h04⟩,
          ⟨ht0_out.2.1, ht01, ht0_out.2.2.1, ht02, ht0_out.2.2.2.1, ht0_out.2.2.2.2⟩,
          ⟨ht1_out.2.1.symm, h12, ht2_out.2.1.symm, h13, h14⟩,
          ⟨ht1_out.2.2.1, ht12, ht1_out.2.2.2.1, ht1_out.2.2.2.2⟩,
          ⟨ht2_out.2.2.1.symm, h23, h24⟩,
          ⟨ht2_out.2.2.2.1, ht2_out.2.2.2.2⟩, h34⟩
      exact mk_c8 G hno8 hnd h0t0 h1t0.symm h1t1 h2t1.symm h2t2 h3t2.symm e34 e40
    · have ht3_out : t3 ≠ a0 ∧ t3 ≠ a1 ∧ t3 ≠ a2 ∧ t3 ≠ a3 ∧ t3 ≠ a4 :=
        ⟨fun h => hnc03 (h ▸ h3t3).symm, fun h => hnc13 (h ▸ h3t3).symm, fun h => hnc24 (h ▸ h4t3).symm, h3t3.ne.symm, h4t3.ne.symm⟩
      have ht03 : t0 ≠ t3 := fun h =>
        mk_c4 G hno4 ht0_out.1.symm h03 h04 ht0_out.2.2.2.1 ht0_out.2.2.2.2 h34 h0t0 (h ▸ h3t3.symm) e34 e40
      have ht13 : t1 ≠ t3 := fun h =>
        mk_c4 G hno4 ht1_out.2.1.symm h13 h12 ht1_out.2.2.2.1 ht1_out.2.2.1 h23.symm h1t1 (h ▸ h3t3.symm) e23.symm e12.symm
      have hnd : [a0, t0, a1, t1, a2, a3, t3, a4].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ht0_out.1.symm, h01, ht1_out.1.symm, h02, h03, ht3_out.1.symm, h04⟩,
          ⟨ht0_out.2.1, ht01, ht0_out.2.2.1, ht0_out.2.2.2.1, ht03, ht0_out.2.2.2.2⟩,
          ⟨ht1_out.2.1.symm, h12, h13, ht3_out.2.1.symm, h14⟩,
          ⟨ht1_out.2.2.1, ht1_out.2.2.2.1, ht13, ht1_out.2.2.2.2⟩,
          ⟨h23, ht3_out.2.2.1.symm, h24⟩,
          ⟨ht3_out.2.2.2.1.symm, h34⟩, ht3_out.2.2.2.2⟩
      exact mk_c8 G hno8 hnd h0t0 h1t0.symm h1t1 h2t1.symm e23 h3t3 h4t3.symm e40
  have h01 : v0 ≠ v1 := hne_ij 0 1 (by omega) (by omega) (by omega)
  have h02 : v0 ≠ v2 := hne_ij 0 2 (by omega) (by omega) (by omega)
  have h03 : v0 ≠ v3 := hne_ij 0 3 (by omega) (by omega) (by omega)
  have h04 : v0 ≠ v4 := hne_ij 0 4 (by omega) (by omega) (by omega)
  have h12 : v1 ≠ v2 := hne_ij 1 2 (by omega) (by omega) (by omega)
  have h13 : v1 ≠ v3 := hne_ij 1 3 (by omega) (by omega) (by omega)
  have h14 : v1 ≠ v4 := hne_ij 1 4 (by omega) (by omega) (by omega)
  have h23 : v2 ≠ v3 := hne_ij 2 3 (by omega) (by omega) (by omega)
  have h24 : v2 ≠ v4 := hne_ij 2 4 (by omega) (by omega) (by omega)
  have h34 : v3 ≠ v4 := hne_ij 3 4 (by omega) (by omega) (by omega)
  have hnc02 : ¬ G.Adj v0 v2 := fun h => mk_c4 G hno4 h02 h03 h04 h23 h24 h34 h he23 he34 he40
  have hnc03 : ¬ G.Adj v0 v3 := fun h => mk_c4 G hno4 h01 h02 h03 h12 h13 h23 he01 he12 he23 h.symm
  have hnc13 : ¬ G.Adj v1 v3 := fun h => mk_c4 G hno4 h13 h14 h01.symm h34 h03.symm h04.symm h he34 he40 he01
  have hnc14 : ¬ G.Adj v1 v4 := fun h => mk_c4 G hno4 h12 h13 h14 h23 h24 h34 he12 he23 he34 h.symm
  have hnc24 : ¬ G.Adj v2 v4 := fun h => mk_c4 G hno4 h24 h02.symm h12.symm h04.symm h14.symm h01 h he40 he01 he12
  have p01 := no_two_consec_U G hmin hcf he01 he12 hnc02 h02
  have p12 := no_two_consec_U G hmin hcf he12 he23 hnc13 h13
  have p23 := no_two_consec_U G hmin hcf he23 he34 hnc24 h24
  have p34 := no_two_consec_U G hmin hcf he34 he40 (fun h => hnc03 h.symm) h03.symm
  have p40 := no_two_consec_U G hmin hcf he40 he01 (fun h => hnc14 h.symm) h14.symm
  -- At least one cyclic rotation has (P_i ∧ P_{i+1}) ∧ (P_{i+2} ∨ P_{i+3})!
  rcases p01 with h0 | h1
  · rcases p23 with h2 | h3
    · rcases p40 with h4 | _
      · exact hkill v4 v0 v1 v2 v3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23
          he40 he01 he12 he23 he34 h4 h0 (Or.inr h2)
      · rcases p12 with h1 | _
        · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            he01 he12 he23 he34 he40 h0 h1 (Or.inl h2)
        · rcases p34 with h3' | h4'
          · exact hkill v2 v3 v4 v0 v1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01
              he23 he34 he40 he01 he12 h2 h3' (Or.inr h0)
          · exact hkill v4 v0 v1 v2 v3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23
              he40 he01 he12 he23 he34 h4' h0 (Or.inr h2)
    · rcases p12 with h1 | h2
      · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
          he01 he12 he23 he34 he40 h0 h1 (Or.inr h3)
      · exact hkill v2 v3 v4 v0 v1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01
          he23 he34 he40 he01 he12 h2 h3 (Or.inr h0)
  · rcases p34 with h3 | h4
    · rcases p23 with h2 | _
      · exact hkill v1 v2 v3 v4 v0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm
          he12 he23 he34 he40 he01 h1 h2 (Or.inl h3)
      · rcases p40 with h4' | h0'
        · exact hkill v3 v4 v0 v1 v2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12
            he34 he40 he01 he12 he23 h3 h4' (Or.inr h1)
        · exact hkill v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            he01 he12 he23 he34 he40 h0' h1 (Or.inr h3)
    · rcases p23 with h2 | h3
      · exact hkill v1 v2 v3 v4 v0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm
          he12 he23 he34 he40 he01 h1 h2 (Or.inr h4)
      · exact hkill v3 v4 v0 v1 v2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12
          he34 he40 he01 he12 he23 h3 h4 (Or.inr h1)

end W3ClawFreeNoC5


namespace W3ClawFreeQuotientW7

open SimpleGraph Finset

private lemma hc4_to_or
    {V : Type*} {G : SimpleGraph V}
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) :
    ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
  intro a x b y hax hxb hby hya
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr (hc4 a b x y hab hax hxb.symm hya.symm hby)

private lemma exists_pow2_in_interval :
    ∀ a : ℕ, 3 ≤ a → ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a - 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h4 : a ≤ 4
    · exact ⟨2, le_rfl, by omega, by omega⟩
    · have hhalf_ge : 3 ≤ (a + 1) / 2 := by omega
      have hhalf_lt : (a + 1) / 2 < a := by omega
      obtain ⟨k, hk2, hlo, hhi⟩ := ih ((a + 1) / 2) hhalf_lt hhalf_ge
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

private lemma walkOfChain_length {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (L : List V) (b : V)
      (_ : ∀ hne : L ≠ [], G.Adj a (L.head hne))
      (_ : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
      (_ : ∀ hne : L ≠ [], G.Adj (L.getLast hne) b)
      (_ : L = [] → G.Adj a b),
      ∃ p : G.Walk a b, p.length = L.length + 1 ∧ p.support = a :: L ++ [b]
  | a, [], b, _, _, _, h0 => ⟨Walk.cons (h0 rfl) Walk.nil, rfl, rfl⟩
  | a, x :: xs, b, h1, h2, h3, _ => by
    have hax : G.Adj a x := h1 (List.cons_ne_nil x xs)
    have h1' : ∀ hne : xs ≠ [], G.Adj x (xs.head hne) := by
      intro hne
      have h0lt : 0 + 1 < (x :: xs).length := by
        cases xs with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp
      have hstep := h2 0 h0lt
      cases xs with
      | nil => exact (hne rfl).elim
      | cons y ys => exact hstep
    have h2' : ∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1] := by
      intro i hi
      exact h2 (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
    have h3' : ∀ hne : xs ≠ [], G.Adj (xs.getLast hne) b := by
      intro hne
      simpa [List.getLast_cons hne] using h3 (List.cons_ne_nil x xs)
    have h0' : xs = [] → G.Adj x b := by
      intro hnil
      subst hnil
      simpa using h3 (List.cons_ne_nil x [])
    obtain ⟨p, hlen, hsup⟩ := walkOfChain_length x xs b h1' h2' h3' h0'
    exact ⟨Walk.cons hax p, by simp [hlen], by simp [hsup]⟩

private lemma cycle_of_nodup_chain {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length)
    (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = rest.length + 1 := by
  have hne : rest ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨p, hplen, hpsup⟩ := walkOfChain_length a rest a hfirst hchain hlast
    (fun h => (hne h).elim)
  cases p with
  | nil => simp at hplen
  | cons h1 q =>
    refine ⟨a, .cons h1 q, ?_, hplen⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    apply Walk.IsPath.mk'
    have hq_sup : q.support = rest ++ [a] := by
      have hs : a :: q.support = a :: (rest ++ [a]) := by simpa using hpsup
      exact (List.cons.inj hs).2
    have htail : (Walk.cons h1 q).tail.support = rest ++ [a] := by
      simpa using hq_sup
    rw [htail, List.nodup_append]
    have hnd_a : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨hnd_r, List.nodup_singleton a, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hnd_a hx

private lemma cycle_of_chain_list
    {V : Type*} {G : SimpleGraph V}
    (L : List V) (hne : L ≠ []) (hlen : 3 ≤ L.length) (hnd : L.Nodup)
    (hch : L.IsChain G.Adj) (hwrap : G.Adj (L.getLast hne) (L.head hne)) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = L.length := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    have hrest_ge2 : 2 ≤ rest.length := by simp at hlen; omega
    have hfirst : ∀ hneR : rest ≠ [], G.Adj a (rest.head hneR) := by
      intro hneR
      cases rest with
      | nil => exact (hneR rfl).elim
      | cons b bs => exact (List.isChain_cons_cons.mp hch).1
    have hchain_rest : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1] := by
      have hcr : rest.IsChain G.Adj := (List.isChain_cons.mp hch).2
      exact fun i hi => hcr.getElem i hi
    have hlast_rest : ∀ hneR : rest ≠ [], G.Adj (rest.getLast hneR) a := by
      intro hneR
      simpa [List.getLast_cons hneR] using hwrap
    obtain ⟨v, w, hw, hwlen⟩ := cycle_of_nodup_chain hrest_ge2 hnd hfirst hchain_rest hlast_rest
    exact ⟨v, w, hw, by simpa using hwlen⟩

private lemma list_chain_of_walk
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ (L : List V) (hne : L ≠ []),
      L.head hne = u ∧ L.getLast hne = v ∧ L.IsChain G.Adj := by
  induction p with
  | @nil a =>
    exact ⟨[a], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton a⟩
  | @cons a b c hab q ih =>
    obtain ⟨L, hne, hhead, hlast, hch⟩ := ih
    refine ⟨a :: L, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
    · rw [List.getLast_cons hne]; exact hlast
    · rw [List.isChain_cons]
      refine ⟨?_, hch⟩
      intro x hx
      rw [List.head?_eq_some_head hne] at hx
      rw [← Option.some.inj hx, hhead]
      exact hab

private lemma reachable_of_chain_mem
    {V : Type*} {G : SimpleGraph V} :
    ∀ {L : List V} (hne : L ≠ []), L.IsChain G.Adj →
      ∀ x ∈ L, G.Reachable (L.head hne) x := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons a t ih =>
    intro _ hch x hx
    simp only [List.head_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact SimpleGraph.Reachable.refl x
    · cases t with
      | nil => exact (List.not_mem_nil hxt).elim
      | cons b t' =>
        rw [List.isChain_cons_cons] at hch
        have hreach := ih (List.cons_ne_nil b t') hch.2 x hxt
        simp only [List.head_cons] at hreach
        exact hch.1.reachable.trans hreach

private lemma isChain_take
    {V : Type*} {R : V → V → Prop} {L : List V} (hch : L.IsChain R) (k : ℕ) :
    (L.take k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt2 : i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_take]
  exact hch.getElem i hlt2

private lemma isChain_drop
    {V : Type*} {R : V → V → Prop} {L : List V} (hch : L.IsChain R) (k : ℕ) :
    (L.drop k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt : k + i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_drop]
  have h := hch.getElem (k + i) hlt
  convert h using 2
  omega

private lemma append_chain_list
    {V : Type*} {R : V → V → Prop} {L1 L2 : List V}
    (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (hc1 : L1.IsChain R) (hc2 : L2.IsChain R)
    (hedge : R (L1.getLast h1) (L2.head h2)) :
    (L1 ++ L2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, ?_⟩
  intro a ha b hb
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hedge

private lemma take_getLast_eq
    {V : Type*} {L : List V} {i : ℕ} (hi : i < L.length)
    (hne : L.take (i + 1) ≠ []) :
    (L.take (i + 1)).getLast hne = L[i]'hi := by
  rw [List.getLast_eq_getElem, List.getElem_take]
  congr 1
  rw [List.length_take_of_le (by omega)]
  omega

private lemma drop_getLast_eq
    {V : Type*} {L : List V} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) (hneL : L ≠ []) :
    (L.drop j).getLast hne = L.getLast hneL := by
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
  congr 1
  rw [List.length_drop]
  omega

private lemma drop_head_eq
    {V : Type*} {L : List V} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) :
    (L.drop j).head hne = L[j]'hj := by
  rw [List.head_eq_getElem_zero, List.getElem_drop]
  congr 1

private lemma take_head_eq
    {V : Type*} {L : List V} {i : ℕ}
    (hne : L.take (i + 1) ≠ []) (hneL : L ≠ []) :
    (L.take (i + 1)).head hne = L.head hneL := by
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]

private lemma exists_detour_expanded_chain
    {V : Type*} (H T : SimpleGraph V)
    (hTsub : ∀ a b, T.Adj a b → H.Adj a b)
    (hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b)
    (hc4 : ∀ a x b y : V, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {u v : V} (hreach : T.Reachable u v) :
    ∃ r : ℕ, (u ≠ v → 1 ≤ r) ∧ (¬ T.Adj u v → u ≠ v → 2 ≤ r) ∧
      (∃ S : Finset (Finset V), S.card = r ∧
        ∀ s ∈ S, T.IsNClique 3 s ∧ ∀ x ∈ s, T.Reachable u x) ∧
      ∀ k : ℕ, k ≤ r →
        ∃ (M : List V) (hne : M ≠ []),
          M.length = r + 1 + k ∧
          M.head hne = u ∧
          M.getLast hne = v ∧
          M.Nodup ∧
          M.IsChain H.Adj ∧
          (∀ x ∈ M, T.Reachable u x) := by
  classical
  have hex : ∃ n : ℕ, ∃ (L : List V) (hne : L ≠ []),
      L.length = n ∧ L.head hne = u ∧ L.getLast hne = v ∧ L.IsChain T.Adj := by
    obtain ⟨p⟩ := hreach
    obtain ⟨L, hne, hh, hl, hch⟩ := list_chain_of_walk p
    exact ⟨L.length, L, hne, rfl, hh, hl, hch⟩
  let n := Nat.find hex
  obtain ⟨L, hne, hlen, hhead, hlast, hch⟩ := Nat.find_spec hex
  have hmin : ∀ (L' : List V) (hne' : L' ≠ []),
      L'.head hne' = u → L'.getLast hne' = v → L'.IsChain T.Adj → n ≤ L'.length := by
    intro L' hne' hh' hl' hch'
    exact Nat.find_min' hex ⟨L', hne', rfl, hh', hl', hch'⟩
  have hn_pos : 1 ≤ n := by
    have : 0 < L.length := List.length_pos_of_ne_nil hne
    omega
  have hnd_lt : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → L[i]'hi ≠ L[j]'hj := by
    intro i j hi hj hlt heq
    let L1 := L.take (i + 1)
    let L2 := L.drop (j + 1)
    have hL1_len : L1.length = i + 1 := List.length_take_of_le (by omega)
    have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
    have hL1_head : L1.head hL1_ne = u := (take_head_eq hL1_ne hne).trans hhead
    by_cases hjlast : j + 1 = L.length
    · have hL1_last : L1.getLast hL1_ne = v := by
        rw [take_getLast_eq hi hL1_ne, heq, ← hlast, List.getLast_eq_getElem]
        congr 1; omega
      have hge := hmin L1 hL1_ne hL1_head hL1_last (isChain_take hch (i + 1))
      omega
    · have hj1 : j + 1 < L.length := by omega
      have hL2_len : L2.length = L.length - (j + 1) := List.length_drop
      have hL2_ne : L2 ≠ [] := by intro h; rw [h] at hL2_len; simp at hL2_len; omega
      have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
      have hh12 : (L1 ++ L2).head hne12 = u := by
        rw [List.head_append_of_ne_nil hL1_ne]; exact hL1_head
      have hl12 : (L1 ++ L2).getLast hne12 = v := by
        rw [List.getLast_append_of_ne_nil _ hL2_ne]
        exact (drop_getLast_eq hj1 hL2_ne hne).trans hlast
      have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
        rw [take_getLast_eq hi hL1_ne, drop_head_eq hj1 hL2_ne, heq]
        exact hch.getElem j hj1
      have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1))
        (isChain_drop hch (j + 1)) hedge
      have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
      rw [List.length_append, hL1_len, hL2_len] at hge
      omega
  have hnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hnd_lt i j hi hj hlt heq).elim
    · rfl
    · exact (hnd_lt j i hj hi hgt heq.symm).elim
  have hno_chord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 1 < j → ¬ T.Adj (L[i]'hi) (L[j]'hj) := by
    intro i j hi hj hij hadj
    let L1 := L.take (i + 1)
    let L2 := L.drop j
    have hL1_len : L1.length = i + 1 := List.length_take_of_le (by omega)
    have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
    have hL2_len : L2.length = L.length - j := List.length_drop
    have hL2_ne : L2 ≠ [] := by intro h; rw [h] at hL2_len; simp at hL2_len; omega
    have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
    have hh12 : (L1 ++ L2).head hne12 = u := by
      rw [List.head_append_of_ne_nil hL1_ne]
      exact (take_head_eq hL1_ne hne).trans hhead
    have hl12 : (L1 ++ L2).getLast hne12 = v := by
      rw [List.getLast_append_of_ne_nil _ hL2_ne]
      exact (drop_getLast_eq hj hL2_ne hne).trans hlast
    have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
      rw [take_getLast_eq hi hL1_ne, drop_head_eq hj hL2_ne]
      exact hadj
    have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1))
      (isChain_drop hch j) hedge
    have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
    rw [List.length_append, hL1_len, hL2_len] at hge
    omega
  let r := n - 1
  have hr_eq : r + 1 = n := by omega
  have hstep : ∀ i : Fin r, T.Adj (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) :=
    fun i => hch.getElem i.val (by omega)
  have hz_ex : ∀ i : Fin r, ∃ z : V,
      T.Adj (L[i.val]'(by omega)) z ∧ T.Adj z (L[i.val + 1]'(by omega)) :=
    fun i => hTtri _ _ (hstep i)
  choose z hz1 hz2 using hz_ex
  have hz_not_mem : ∀ i : Fin r, z i ∉ L := by
    intro i hmem
    obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hmem
    have ha1 : T.Adj (L[i.val]'(by omega)) (L[j]'hj) := hzj ▸ hz1 i
    have ha2 : T.Adj (L[j]'hj) (L[i.val + 1]'(by omega)) := hzj ▸ hz2 i
    rcases lt_trichotomy j i.val with hlt | heq | hgt
    · by_cases hji : j + 1 = i.val
      · exact hno_chord j (i.val + 1) hj (by omega) (by omega) ha2
      · exact hno_chord j i.val hj (by omega) (by omega) ha1.symm
    · subst heq; exact T.ne_of_adj ha1 rfl
    · by_cases hji1 : j = i.val + 1
      · subst hji1; exact T.ne_of_adj ha2 rfl
      · exact hno_chord i.val j (by omega) hj (by omega) ha1
  have hz_ne_lt : ∀ i j : Fin r, i.val < j.val → z i ≠ z j := by
    intro i j hlt heq
    by_cases hji : j.val = i.val + 1
    · have hLj_eq : (L[j.val]'(by omega)) = L[i.val + 1]'(by omega) := by congr 1
      have ha1 : H.Adj (L[i.val]'(by omega)) (z i) := hTsub _ _ (hz1 i)
      have ha2 : H.Adj (z i) (L[j.val + 1]'(by omega)) := hTsub _ _ (heq ▸ hz2 j)
      have ha3 : H.Adj (L[j.val + 1]'(by omega)) (L[i.val + 1]'(by omega)) :=
        hTsub _ _ (hLj_eq ▸ (hstep j).symm)
      have ha4 : H.Adj (L[i.val + 1]'(by omega)) (L[i.val]'(by omega)) :=
        hTsub _ _ (hstep i).symm
      rcases hc4 _ _ _ _ ha1 ha2 ha3 ha4 with h | h
      · exact hnd_lt i.val (j.val + 1) (by omega) (by omega) (by omega) h
      · exact H.ne_of_adj (hTsub _ _ (hz2 i)) h
    · let L1 := L.take (i.val + 1)
      let L2 := z i :: L.drop (j.val + 1)
      have hL1_len : L1.length = i.val + 1 := List.length_take_of_le (by omega)
      have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
      have hL2_ne : L2 ≠ [] := List.cons_ne_nil _ _
      have hj1 : j.val + 1 < L.length := by omega
      have hdrop_len : (L.drop (j.val + 1)).length = L.length - (j.val + 1) := List.length_drop
      have hdrop_ne : L.drop (j.val + 1) ≠ [] := by
        intro h; rw [h] at hdrop_len; simp at hdrop_len; omega
      have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
      have hh12 : (L1 ++ L2).head hne12 = u := by
        rw [List.head_append_of_ne_nil hL1_ne]
        exact (take_head_eq hL1_ne hne).trans hhead
      have hl12 : (L1 ++ L2).getLast hne12 = v := by
        rw [List.getLast_append_of_ne_nil _ hL2_ne, List.getLast_cons hdrop_ne]
        exact (drop_getLast_eq hj1 hdrop_ne hne).trans hlast
      have hch2 : L2.IsChain T.Adj := by
        rw [List.isChain_cons]
        refine ⟨?_, isChain_drop hch (j.val + 1)⟩
        intro x hx
        rw [List.head?_eq_some_head hdrop_ne] at hx
        rw [← Option.some.inj hx, drop_head_eq hj1 hdrop_ne]
        exact heq ▸ hz2 j
      have hedge : T.Adj (L1.getLast hL1_ne) (L2.head hL2_ne) := by
        rw [take_getLast_eq (by omega) hL1_ne]
        exact hz1 i
      have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i.val + 1)) hch2 hedge
      have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
      rw [List.length_append, List.length_cons, hL1_len, hdrop_len] at hge
      omega
  have hz_inj : Function.Injective z := by
    intro i j heq
    rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
    · exact (hz_ne_lt i j hlt heq).elim
    · exact Fin.ext heqv
    · exact (hz_ne_lt j i hgt heq.symm).elim
  have hLreach : ∀ w ∈ L, T.Reachable u w :=
    fun w hw => hhead ▸ reachable_of_chain_mem hne hch w hw
  let tri : Fin r → Finset V := fun i =>
    {L[i.val]'(by omega), L[i.val + 1]'(by omega), z i}
  have htri_inj : Function.Injective tri := by
    intro i j hij
    have hz_in : z i ∈ tri j := by
      rw [← hij]
      simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with h | h | h
    · exact (hz_not_mem i (h ▸ List.getElem_mem _)).elim
    · exact (hz_not_mem i (h ▸ List.getElem_mem _)).elim
    · exact hz_inj h
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro huv
    by_contra hr0
    have hn1 : L.length = 1 := by omega
    have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem_zero hne
    have h1 : L.getLast hne = L[0]'(by omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    exact huv (hhead.symm.trans (h0.trans (h1.symm.trans hlast)))
  · intro hnoT huv
    by_contra hrlt
    have hr1 : r = 1 := by
      by_contra hrne
      have hn1 : L.length = 1 := by omega
      have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem_zero hne
      have h1 : L.getLast hne = L[0]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact huv (hhead.symm.trans (h0.trans (h1.symm.trans hlast)))
    have hn2 : L.length = 2 := by omega
    have hu0 : u = L[0]'(by omega) := hhead.symm.trans (List.head_eq_getElem_zero hne)
    have hv1 : v = L[1]'(by omega) := by
      calc v = L.getLast hne := hlast.symm
        _ = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
        _ = L[1]'(by omega) := by congr 1; omega
    have hadj01 : T.Adj (L[0]'(by omega)) (L[1]'(by omega)) := hch.getElem 0 (by omega)
    exact hnoT (by convert hadj01)
  · refine ⟨Finset.univ.image tri, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ htri_inj, Finset.card_univ, Fintype.card_fin]
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨?_, ?_⟩
      · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hstep i, hz1 i, (hz2 i).symm⟩
      · intro x hx
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hLreach _ (List.getElem_mem _)
        · exact hLreach _ (List.getElem_mem _)
        · exact (hLreach _ (List.getElem_mem _)).trans (hz1 i).reachable
  · intro k hk
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset (Fin r))) (n := k) (by simpa using hk)
    let block : Fin r → List V := fun i =>
      if i ∈ S then [L[i.val]'(by omega), z i] else [L[i.val]'(by omega)]
    let prefixM : List V := (List.finRange r).flatMap block
    let M : List V := prefixM ++ [L[r]'(by omega)]
    have hM_ne : M ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hM_len : M.length = r + 1 + k := by
      have hpref : prefixM.length = ∑ i : Fin r, (block i).length := by
        dsimp only [prefixM]
        rw [List.length_flatMap, Fin.sum_univ_def]
      have hsum : ∑ i : Fin r, (block i).length = r + S.card := by
        have hterm : ∀ i : Fin r, (block i).length = 1 + if i ∈ S then 1 else 0 := by
          intro i; dsimp only [block]; split_ifs <;> rfl
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Nat.cast_id]
      simp only [M, List.length_append, List.length_singleton, hpref, hsum, hScard]
      omega
    have hM_last : M.getLast hM_ne = v := by
      simp only [M, List.getLast_append_singleton]
      calc L[r]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        _ = L.getLast hne := (List.getLast_eq_getElem hne).symm
        _ = v := hlast
    have hM_mem_block : ∀ x ∈ prefixM,
        (∃ i : Fin r, x = L[i.val]'(by omega)) ∨ (∃ i : Fin r, x = z i) := by
      intro x hx
      obtain ⟨i, _, hxb⟩ := List.mem_flatMap.mp hx
      dsimp only [block] at hxb
      split_ifs at hxb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · simp only [List.mem_singleton] at hxb
        exact Or.inl ⟨i, hxb⟩
    have hpref_nd : prefixM.Nodup := by
      dsimp only [prefixM]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        dsimp only [block]
        split_ifs
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro heq
          exact hz_not_mem i (heq ▸ List.getElem_mem _)
        · exact List.nodup_singleton _
      · exact (List.nodup_finRange r).pairwise_of_forall_ne (fun i _ j _ hij => by
          intro x hxi hxj
          have hx1 : x = L[i.val]'(by omega) ∨ x = z i := by
            dsimp only [block] at hxi
            split_ifs at hxi <;> simp at hxi <;> tauto
          have hx2 : x = L[j.val]'(by omega) ∨ x = z j := by
            dsimp only [block] at hxj
            split_ifs at hxj <;> simp at hxj <;> tauto
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hv := congrArg Fin.val
              (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h)
            simp only at hv
            exact hij (Fin.ext hv)
          · exact hz_not_mem j (h ▸ List.getElem_mem _)
          · exact hz_not_mem i (h.symm ▸ List.getElem_mem _)
          · exact hij (hz_inj h))
    have hM_nd : M.Nodup := by
      rw [List.nodup_append]
      refine ⟨hpref_nd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy hxy
      rcases hM_mem_block _ hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hv := congrArg Fin.val (hinj (a₁ := ⟨r, by omega⟩) (a₂ := ⟨i.val, by omega⟩) hi)
        simp only at hv
        have hilt := i.isLt
        omega
      · exact hz_not_mem i (hi ▸ List.getElem_mem _)
    have hM_reach : ∀ x ∈ M, T.Reachable u x := by
      intro x hx
      rcases List.mem_append.mp hx with hxp | hxs
      · rcases hM_mem_block x hxp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hLreach _ (List.getElem_mem _)
        · exact (hLreach _ (List.getElem_mem _)).trans (hz1 i).reachable
      · rw [List.mem_singleton] at hxs
        subst hxs
        exact hLreach _ (List.getElem_mem _)
    have haux : ∀ m : ℕ, (hm : m ≤ r) →
        ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m =
            L[m]'(by omega) ∧
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).IsChain H.Adj := by
      intro m hm
      have hgen : ∀ d : ℕ, ∀ m : ℕ, d = r - m → (hm : m ≤ r) →
          ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
            (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m =
              L[m]'(by omega) ∧
            (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).IsChain H.Adj := by
        intro d
        induction d with
        | zero =>
          intro m hd hm
          have hmr : m = r := by omega
          subst hmr
          have hdrop : (List.finRange r).drop r = [] := List.drop_eq_nil_of_le (by simp)
          refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_⟩
          · simp [hdrop]
          · simp [hdrop]
        | succ d ih =>
          intro m hd hm
          have hmlt : m < r := by omega
          obtain ⟨hne_next, hhead_next, hch_next⟩ := ih (m + 1) (by omega) (by omega)
          have hdrop_eq : (List.finRange r).drop m =
              ⟨m, hmlt⟩ :: (List.finRange r).drop (m + 1) := by
            rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
            simp
          let tailL := ((List.finRange r).drop (m + 1)).flatMap block ++ [L[r]'(by omega)]
          have hfull_eq : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] =
              block ⟨m, hmlt⟩ ++ tailL := by
            rw [hdrop_eq, List.flatMap_cons, List.append_assoc]
          have hne_cur : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          refine ⟨hne_cur, ?_, ?_⟩
          · have hb_ne : block ⟨m, hmlt⟩ ≠ [] := by
              dsimp only [block]; split_ifs <;> exact List.cons_ne_nil _ _
            have hhead_b : (block ⟨m, hmlt⟩).head hb_ne = L[m]'(by omega) := by
              dsimp only [block]; split_ifs <;> rfl
            calc
              (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_cur
                  = (block ⟨m, hmlt⟩ ++ tailL).head
                      (List.append_ne_nil_of_left_ne_nil hb_ne _) := by
                congr 1
              _ = (block ⟨m, hmlt⟩).head hb_ne := List.head_append_of_ne_nil hb_ne
              _ = L[m]'(by omega) := hhead_b
          · rw [hfull_eq]
            dsimp only [block]
            split_ifs
            · change (L[m]'(by omega) :: z ⟨m, hmlt⟩ :: tailL).IsChain H.Adj
              rw [List.isChain_cons_cons, List.isChain_cons]
              refine ⟨hTsub _ _ (hz1 ⟨m, hmlt⟩), ?_, hch_next⟩
              intro x hx
              rw [List.head?_eq_some_head hne_next] at hx
              rw [← Option.some.inj hx, hhead_next]
              exact hTsub _ _ (hz2 ⟨m, hmlt⟩)
            · change (L[m]'(by omega) :: tailL).IsChain H.Adj
              rw [List.isChain_cons]
              refine ⟨?_, hch_next⟩
              intro x hx
              rw [List.head?_eq_some_head hne_next] at hx
              rw [← Option.some.inj hx, hhead_next]
              exact hTsub _ _ (hstep ⟨m, hmlt⟩)
      exact hgen (r - m) m rfl hm
    obtain ⟨hne0, hhead0, hchain0⟩ := haux 0 (Nat.zero_le r)
    have hM_head : M.head hM_ne = u := by
      have h1 : M.head hM_ne = L[0]'(by omega) := by simpa [M, prefixM] using hhead0
      rw [h1, ← List.head_eq_getElem_zero hne, hhead]
    have hM_chain : M.IsChain H.Adj := by simpa [M, prefixM] using hchain0
    exact ⟨M, hM_ne, hM_len, hM_head, hM_last, hM_nd, hM_chain, hM_reach⟩

/-- Every simple cycle in the triangle-edge subgraph `T` of a `C4`-free graph with no
`2^k`-cycle (`k >= 2`) has length 3. -/
theorem no_cycle_ge_four_in_T
    {V : Type*} {G T : SimpleGraph V}
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {v0 : V} (w0 : T.Walk v0 v0) (hw0 : w0.IsCycle) :
    w0.length = 3 := by
  classical
  have hc4' := hc4_to_or hc4
  by_contra hne3
  have hge4 : 4 ≤ w0.length := by have := hw0.three_le_length; omega
  have hPex : ∃ s : ℕ, 4 ≤ s ∧ ∃ (v : V) (w : T.Walk v v), w.IsCycle ∧ w.length = s :=
    ⟨w0.length, hge4, v0, w0, hw0, rfl⟩
  set s := Nat.find hPex with hs_def
  obtain ⟨hs4, v, w, hw, hwlen⟩ := Nat.find_spec hPex
  rw [← hs_def] at hs4 hwlen
  have hmin : ∀ m : ℕ, 4 ≤ m → (∃ (u : V) (p : T.Walk u u), p.IsCycle ∧ p.length = m) → s ≤ m :=
    fun m hm1 hm2 => Nat.find_min' hPex ⟨hm1, hm2⟩
  let f : Fin s → V := fun i => w.getVert i.val
  let nxt : Fin s → Fin s := fun i => ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hsup_len : w.support.length = s + 1 := by rw [Walk.length_support, hwlen]
    have htail : w.support.tail.Nodup := hw.support_nodup
    have htail_len : w.support.tail.length = s := by simp [hsup_len]
    have htail_get : ∀ k (hk : k < s), w.support.tail[k]'(by omega) = w.getVert (k + 1) := by
      intro k hk
      have h1 : w.support.tail[k]'(by omega) = w.support[k + 1]'(by omega) := by
        rw [List.getElem_tail]
      rw [h1, Walk.getVert_eq_support_getElem w (by omega)]
    have hlast : w.getVert s = w.getVert 0 := by
      rw [Walk.getVert_zero, ← hwlen, Walk.getVert_length]
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · exfalso
      have hget : w.support.tail[j.val - 1]'(by omega) = w.support.tail[s - 1]'(by omega) := by
        rw [htail_get (j.val - 1) (by omega), htail_get (s - 1) (by omega),
          show j.val - 1 + 1 = j.val by omega, show s - 1 + 1 = s by omega, hlast]
        exact hij.symm.trans (congrArg w.getVert hi0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨j.val - 1, by omega⟩) (a₂ := ⟨s - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
    · exfalso
      have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[s - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (s - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show s - 1 + 1 = s by omega, hlast]
        exact hij.trans (congrArg w.getVert hj0)
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨s - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
    · have hget : w.support.tail[i.val - 1]'(by omega) = w.support.tail[j.val - 1]'(by omega) := by
        rw [htail_get (i.val - 1) (by omega), htail_get (j.val - 1) (by omega),
          show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega]
        exact hij
      have hfin := (List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩) hget
      have := congrArg Fin.val hfin; dsimp at this; omega
  have hf_stepT : ∀ i : Fin s, T.Adj (f i) (f (nxt i)) := by
    intro i
    dsimp only [f, nxt]
    by_cases hlt : i.val + 1 < s
    · rw [Nat.mod_eq_of_lt hlt]
      exact w.adj_getVert_succ (by omega)
    · have heq : i.val + 1 = s := by omega
      have hlast : w.getVert s = w.getVert 0 := by
        rw [Walk.getVert_zero, ← hwlen, Walk.getVert_length]
      rw [heq, Nat.mod_self, ← hlast]
      simpa [heq] using w.adj_getVert_succ (i := i.val) (by omega)
  have hf_step : ∀ i : Fin s, G.Adj (f i) (f (nxt i)) := fun i => ((hTdef _ _).1 (hf_stepT i)).1
  have hs5 : 5 ≤ s := by
    by_contra hlt5
    have hs_eq4 : s = 4 := by omega
    have e0 := hf_step ⟨0, by omega⟩
    have e1 := hf_step ⟨1, by omega⟩
    have e2 := hf_step ⟨2, by omega⟩
    have e3 := hf_step ⟨3, by omega⟩
    have h01 : nxt ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h12 : nxt ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h23 : nxt ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    have h30 : nxt ⟨3, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [nxt, hs_eq4])
    rw [h01] at e0; rw [h12] at e1; rw [h23] at e2; rw [h30] at e3
    rcases hc4' _ _ _ _ e0 e1 e2 e3 with h | h
    · have := congrArg Fin.val (hf_inj h); simp at this
    · have := congrArg Fin.val (hf_inj h); simp at this
  have hno_Tchord : ∀ i j : Fin s, T.Adj (f i) (f j) → j = nxt i ∨ i = nxt j := by
    intro i j hij
    by_contra hnot
    push Not at hnot
    obtain ⟨hjne, hine⟩ := hnot
    have hne : i ≠ j := fun h => T.loopless.irrefl _ (h ▸ hij)
    let d : ℕ := (j.val + s - i.val) % s
    have hd_pos : 0 < d := by
      dsimp only [d]
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : d < s := Nat.mod_lt _ (by omega)
    have hd_ne1 : d ≠ 1 := by
      intro h1
      apply hjne
      apply Fin.ext
      dsimp only [nxt, d] at h1 ⊢
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        have hi : i.val + 1 = s := by omega
        have hj0 : j.val = 0 := by omega
        rw [hi, Nat.mod_self, hj0]
    have hd_nes1 : d ≠ s - 1 := by
      intro h1
      apply hine
      apply Fin.ext
      dsimp only [nxt, d] at h1 ⊢
      by_cases hlt : i.val < j.val
      · have : (j.val + s - i.val) % s = j.val - i.val := by
          rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1
        have hj : j.val + 1 = s := by omega
        have hi0 : i.val = 0 := by omega
        rw [hj, Nat.mod_self, hi0]
      · have : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have harc_cyc : ∀ (a b : Fin s) (L : ℕ), 3 ≤ L → L ≤ s - 2 →
        b.val = (a.val + L) % s → T.Adj (f b) (f a) → False := by
      intro a b L hL3 hLs hb habT
      let Llist : List V := (List.range L).map
        (fun t => f ⟨(a.val + t + 1) % s, Nat.mod_lt _ (by omega)⟩)
      have hLlen : Llist.length = L := by simp [Llist]
      have hndL : (f a :: Llist).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          simp only [Llist, List.mem_map, List.mem_range] at hmem
          obtain ⟨t, ht, heq⟩ := hmem
          have hval := congrArg Fin.val (hf_inj heq)
          dsimp only at hval
          have hmod : (a.val + t + 1) % s ≠ a.val := by
            by_cases h1 : a.val + t + 1 < s
            · rw [Nat.mod_eq_of_lt h1]; omega
            · rw [show a.val + t + 1 = (a.val + t + 1 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          exact hmod hval
        · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
          intro t1 ht1 t2 ht2 heq
          simp only [List.mem_range] at ht1 ht2
          have hval := congrArg Fin.val (hf_inj heq)
          dsimp only at hval
          by_cases h1 : a.val + t1 + 1 < s <;> by_cases h2 : a.val + t2 + 1 < s
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
          · rw [Nat.mod_eq_of_lt h1, show a.val + t2 + 1 = (a.val + t2 + 1 - s) + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt h2, show a.val + t1 + 1 = (a.val + t1 + 1 - s) + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [show a.val + t1 + 1 = (a.val + t1 + 1 - s) + s by omega,
                show a.val + t2 + 1 = (a.val + t2 + 1 - s) + s by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hfirst : ∀ hneL : Llist ≠ [], T.Adj (f a) (Llist.head hneL) := by
        intro hneL
        have hhd : Llist.head hneL = f (nxt a) := by
          rw [List.head_eq_getElem]
          simp only [Llist, List.getElem_map, List.getElem_range]
          rfl
        rw [hhd]; exact hf_stepT a
      have hchain : ∀ k (hk : k + 1 < Llist.length), T.Adj Llist[k] Llist[k + 1] := by
        intro k hk
        simp only [Llist, List.length_map, List.length_range] at hk
        simp only [Llist, List.getElem_map, List.getElem_range]
        have hstep := hf_stepT ⟨(a.val + k + 1) % s, Nat.mod_lt _ (by omega)⟩
        have hnxt : nxt ⟨(a.val + k + 1) % s, Nat.mod_lt _ (by omega)⟩ =
            ⟨(a.val + (k + 1) + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only [nxt]
          rw [Nat.mod_add_mod, show a.val + k + 1 + 1 = a.val + (k + 1) + 1 by omega]
        rwa [hnxt] at hstep
      have hlast : ∀ hneL : Llist ≠ [], T.Adj (Llist.getLast hneL) (f a) := by
        intro hneL
        have hgl : Llist.getLast hneL = f b := by
          rw [List.getLast_eq_getElem]
          simp only [Llist, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          congr 1; apply Fin.ext; dsimp only
          rw [hb, show a.val + (L - 1) + 1 = a.val + L by omega]
        rw [hgl]; exact habT
      obtain ⟨u, cyc, hcyc, hcyclen⟩ :=
        cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
      have hle := hmin (L + 1) (by omega) ⟨u, cyc, hcyc, by rw [hcyclen, hLlen]⟩
      omega
    by_cases hd3 : 3 ≤ d
    · have hj_eq : j.val = (i.val + d) % s := by
        dsimp only [d]
        by_cases hlt : i.val < j.val
        · have hsub : (j.val + s - i.val) % s = j.val - i.val := by
            rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · have hji_lt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          have hsub : (j.val + s - i.val) % s = j.val + s - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hsub, show i.val + (j.val + s - i.val) = j.val + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact harc_cyc i j d hd3 (by omega) hj_eq hij.symm
    · have hd2 : d = 2 := by omega
      have hi_eq : i.val = (j.val + (s - 2)) % s := by
        dsimp only [d] at hd2
        by_cases hlt : i.val < j.val
        · have hsub : (j.val + s - i.val) % s = j.val - i.val := by
            rw [show j.val + s - i.val = (j.val - i.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hd2
          rw [show j.val + (s - 2) = i.val + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        · have hji_lt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          rw [Nat.mod_eq_of_lt (by omega)] at hd2
          rw [show j.val + (s - 2) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      exact harc_cyc j i (s - 2) (by omega) (le_refl _) hi_eq hij
  have hex_z : ∀ i : Fin s, ∃ z : V, G.Adj (f i) z ∧ G.Adj z (f (nxt i)) := by
    intro i
    obtain ⟨z, h1, h2⟩ := ((hTdef _ _).1 (hf_stepT i)).2
    exact ⟨z, h1, h2.symm⟩
  choose z hz_l hz_r using hex_z
  have hz_out : ∀ i j : Fin s, z i ≠ f j := by
    intro i j heq
    have hT1 : T.Adj (f i) (f j) :=
      (hTdef _ _).2 ⟨heq ▸ hz_l i, f (nxt i), hf_step i, heq ▸ hz_r i⟩
    have hT2 : T.Adj (f j) (f (nxt i)) :=
      (hTdef _ _).2 ⟨heq ▸ hz_r i, f i, (heq ▸ hz_l i).symm, (hf_step i).symm⟩
    rcases hno_Tchord i j hT1 with rfl | hi_eq
    · exact G.loopless.irrefl _ (heq ▸ hz_r i)
    · rcases hno_Tchord j (nxt i) hT2 with h1 | h2
      · have hji : f i = f (nxt i) := congrArg f (hi_eq.trans h1.symm)
        exact G.loopless.irrefl _ (hji ▸ hf_step i)
      · have hval1 : i.val = (j.val + 1) % s := congrArg Fin.val hi_eq
        have hval2 : j.val = ((i.val + 1) % s + 1) % s := congrArg Fin.val h2
        rw [Nat.mod_add_mod] at hval2
        have hval3 : j.val = (j.val + 3) % s := by
          calc j.val = (i.val + 1 + 1) % s := hval2
            _ = ((j.val + 1) % s + 1 + 1) % s := by rw [hval1]
            _ = (j.val + 3) % s := by
              rw [Nat.add_assoc, Nat.mod_add_mod,
                show j.val + 1 + (1 + 1) = j.val + 3 by omega]
        by_cases hlt : j.val + 3 < s
        · rw [Nat.mod_eq_of_lt hlt] at hval3; omega
        · rw [show j.val + 3 = (j.val + 3 - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval3; omega
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hT_ir : T.Adj (z i) (f (nxt i)) :=
      (hTdef _ _).2 ⟨hz_r i, f i, (hz_l i).symm, (hf_step i).symm⟩
    have hT_jl : T.Adj (f j) (z i) :=
      (hTdef _ _).2 ⟨hij ▸ hz_l j, f (nxt j), hf_step j, hij ▸ hz_r j⟩
    by_cases hji : j = nxt i
    · subst hji
      rcases hc4' (f i) (f (nxt i)) (f (nxt (nxt i))) (z i)
          (hf_step i) (hf_step (nxt i)) (hij ▸ hz_r (nxt i)).symm (hz_l i).symm with h | h
      · have hval := congrArg Fin.val (hf_inj h)
        dsimp only [nxt] at hval
        rw [Nat.mod_add_mod] at hval
        by_cases h1 : i.val + 2 < s
        · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
        · rw [show i.val + 1 + 1 = (i.val + 2 - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exact hz_out i (nxt i) h.symm
    · by_cases hij' : i = nxt j
      · subst hij'
        rcases hc4' (f j) (f (nxt j)) (f (nxt (nxt j))) (z (nxt j))
            (hf_step j) (hf_step (nxt j)) (hz_r (nxt j)).symm (hij ▸ hz_l j).symm with h | h
        · have hval := congrArg Fin.val (hf_inj h)
          dsimp only [nxt] at hval
          rw [Nat.mod_add_mod] at hval
          by_cases h1 : j.val + 2 < s
          · rw [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
          · rw [show j.val + 1 + 1 = (j.val + 2 - s) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · exact hz_out (nxt j) (nxt j) h.symm
      · let i1 := nxt i
        let d : ℕ := (j.val + s - i1.val) % s
        have hd_lt : d < s := Nat.mod_lt _ (by omega)
        have hi1_ne_j : i1 ≠ j := Ne.symm hji
        have hd_pos : 0 < d := by
          dsimp only [d]
          by_cases hlt : i1.val < j.val
          · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
          · have : j.val < i1.val := by
              have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
              omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hd_ne1 : d ≠ 1 := by
          intro hd1
          have hjeq : j = nxt i1 := by
            apply Fin.ext; dsimp only [nxt, d] at hd1 ⊢
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              rw [Nat.mod_eq_of_lt (by omega)] at hd1
              have : i1.val + 1 = s := by omega
              rw [this, Nat.mod_self]; omega
          rcases hc4' (f i) (f i1) (f j) (z i) (hf_step i) (hjeq ▸ hf_step i1)
              (hij ▸ hz_l j) (hz_l i).symm with h | h
          · exact hne (hf_inj h)
          · exact hz_out i i1 h.symm
        have hd_le : d ≤ s - 3 := by
          by_contra hgt
          have hval_i1 : i1.val = (i.val + 1) % s := rfl
          have hd_cases : d = s - 2 ∨ d = s - 1 := by omega
          rcases hd_cases with hd2 | hd1
          · apply hij'; apply Fin.ext; dsimp only [nxt, d] at hd2 ⊢
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd2
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1
                have hi0 : i.val = 0 := by omega
                have hj1 : j.val + 1 = s := by omega
                rw [hj1, Nat.mod_self, hi0]
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1
                rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              have hsub : (j.val + s - i1.val) % s = j.val + s - i1.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [hsub] at hd2
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1; omega
          · apply hne; apply Fin.ext; dsimp only [d] at hd1
            by_cases hlt : i1.val < j.val
            · rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1
              have : i1.val = 0 := by omega
              have : j.val = s - 1 := by omega
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1; omega
              · omega
            · have : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              rw [Nat.mod_eq_of_lt (by omega)] at hd1
              by_cases h1 : i.val + 1 < s
              · rw [Nat.mod_eq_of_lt h1] at hval_i1; omega
              · have hi_s1 : i.val + 1 = s := by omega
                rw [hi_s1, Nat.mod_self] at hval_i1; omega
        have hd_ge2 : 2 ≤ d := by omega
        let Llist : List V := (List.range (d + 1)).map
          (fun t => f ⟨(i1.val + t) % s, Nat.mod_lt _ (by omega)⟩)
        have hLlen : Llist.length = d + 1 := by simp [Llist]
        have hndL : (z i :: Llist).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            simp only [Llist, List.mem_map, List.mem_range] at hmem
            obtain ⟨t, _, heq⟩ := hmem
            exact hz_out i _ heq.symm
          · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
            intro t1 ht1 t2 ht2 heq
            simp only [List.mem_range] at ht1 ht2
            have hval := congrArg Fin.val (hf_inj heq)
            dsimp only at hval
            by_cases h1 : i1.val + t1 < s <;> by_cases h2 : i1.val + t2 < s
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
            · rw [Nat.mod_eq_of_lt h1, show i1.val + t2 = (i1.val + t2 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [Nat.mod_eq_of_lt h2, show i1.val + t1 = (i1.val + t1 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [show i1.val + t1 = (i1.val + t1 - s) + s by omega,
                  show i1.val + t2 = (i1.val + t2 - s) + s by omega,
                  Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hfirst : ∀ hneL : Llist ≠ [], T.Adj (z i) (Llist.head hneL) := by
          intro _
          have hhd : Llist.head (by simp [Llist]) = f i1 := by
            simp [Llist, List.range_succ_eq_map, Nat.mod_eq_of_lt i1.isLt]
          rw [hhd]; exact hT_ir
        have hchain : ∀ k (hk : k + 1 < Llist.length), T.Adj Llist[k] Llist[k + 1] := by
          intro k hk
          simp only [Llist, List.length_map, List.length_range] at hk
          simp only [Llist, List.getElem_map, List.getElem_range]
          have hstep := hf_stepT ⟨(i1.val + k) % s, Nat.mod_lt _ (by omega)⟩
          have hnxt : nxt ⟨(i1.val + k) % s, Nat.mod_lt _ (by omega)⟩ =
              ⟨(i1.val + (k + 1)) % s, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [nxt]
            rw [Nat.mod_add_mod, show i1.val + k + 1 = i1.val + (k + 1) by omega]
          rwa [hnxt] at hstep
        have hlast : ∀ hneL : Llist ≠ [], T.Adj (Llist.getLast hneL) (z i) := by
          intro hneL
          have hj_eq : j.val = (i1.val + d) % s := by
            dsimp only [d]
            by_cases hlt : i1.val < j.val
            · have hsub : (j.val + s - i1.val) % s = j.val - i1.val := by
                rw [show j.val + s - i1.val = (j.val - i1.val) + s by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hsub, show i1.val + (j.val - i1.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            · have hj_lt : j.val < i1.val := by
                have : i1.val ≠ j.val := fun h => hi1_ne_j (Fin.ext h)
                omega
              have hsub : (j.val + s - i1.val) % s = j.val + s - i1.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [hsub, show i1.val + (j.val + s - i1.val) = j.val + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hgl : Llist.getLast hneL = f j := by
            rw [List.getLast_eq_getElem]
            simp only [Llist, List.length_map, List.length_range, List.getElem_map,
              List.getElem_range]
            congr 1; apply Fin.ext; rw [hj_eq]; simp
          rw [hgl]; exact hT_jl
        obtain ⟨u, cyc, hcyc, hcyclen⟩ :=
          cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
        have hle := hmin (d + 2) (by omega) ⟨u, cyc, hcyc, by rw [hcyclen, hLlen]⟩
        omega
  have hex_pow : ∃ k : ℕ, 3 ≤ k ∧ s ≤ 2 ^ k := by
    refine ⟨max 3 s, le_max_left _ _, ?_⟩
    exact (le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right 3 s))
  set k := Nat.find hex_pow with hk_def
  obtain ⟨hk3, hs_le⟩ := Nat.find_spec hex_pow
  rw [← hk_def] at hk3 hs_le
  have hpow_lt : 2 ^ k < 2 * s := by
    by_cases hk_eq3 : k = 3
    · rw [hk_eq3]; omega
    · have hprev : ¬ (3 ≤ k - 1 ∧ s ≤ 2 ^ (k - 1)) :=
        Nat.find_min hex_pow (by omega : k - 1 < k)
      have hlt : 2 ^ (k - 1) < s := by
        by_contra hge
        exact hprev ⟨by omega, by omega⟩
      have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  let r : ℕ := 2 ^ k - s
  have hr_le : r ≤ s := by omega
  let seg (i : Fin s) : List V := if i.val < r then [f i, z i] else [f i]
  let L : List V := (List.finRange s).flatMap seg
  have hL_len : L.length = s + r := by
    have hflat : L.length = ((List.finRange s).map (fun i => (seg i).length)).sum := by
      simp [L, List.length_flatMap]
    rw [hflat, ← Fin.sum_univ_def]
    have hsplit : ∑ i : Fin s, (seg i).length =
        ∑ i : Fin s, (1 + if i.val < r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _; dsimp only [seg]; split_ifs <;> simp
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun i : Fin s => i.val < r).card = r := by
      have hcard_eq :
          (Finset.univ.filter fun i : Fin s => i.val < r).card = (Finset.range r).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (mem_filter.mp hi).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb
          have hbr : b < r := Finset.mem_range.mp hb
          exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hbr⟩, rfl⟩
      rw [hcard_eq, Finset.card_range]
    simp [hfilt]
  have hL_nd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _; dsimp only [seg]; split_ifs
      · simp [(hz_out i i).symm]
      · simp
    · apply List.Pairwise.imp_of_mem _ (List.nodup_finRange s)
      intro i j _ _ hne x hxi hxj
      dsimp only [seg] at hxi hxj
      split_ifs at hxi hxj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxi with rfl | rfl <;> rcases hxj with h | h
        · exact hne (hf_inj h)
        · exact hz_out j i h.symm
        · exact hz_out i j h
        · exact hne (hz_inj h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxi with rfl | rfl
        · exact hne (hf_inj hxj)
        · exact hz_out i j hxj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        rcases hxj with rfl | rfl
        · exact hne (hf_inj hxi.symm)
        · exact hz_out j i hxi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
        exact hne (hf_inj (hxi.symm.trans hxj))
  have hseg_ne : ∀ i : Fin s, seg i ≠ [] := by intro i; dsimp only [seg]; split_ifs <;> simp
  have hseg_head : ∀ i : Fin s, (seg i).head (hseg_ne i) = f i := by
    intro i; dsimp only [seg]; split_ifs <;> rfl
  have hseg_chain : ∀ i : Fin s, (seg i).IsChain G.Adj := by
    intro i; dsimp only [seg]; split_ifs
    · exact List.IsChain.cons_cons (hz_l i) (List.isChain_singleton _)
    · exact List.isChain_singleton _
  have hseg_last_adj : ∀ i : Fin s, G.Adj ((seg i).getLast (hseg_ne i)) (f (nxt i)) := by
    intro i; dsimp only [seg]; split_ifs
    · simpa using hz_r i
    · simpa using hf_step i
  have hpref : ∀ n : ℕ, (hn : n ≤ s) → (hpos : 0 < n) →
      let P := ((List.finRange s).take n).flatMap seg
      ∃ hne : P ≠ [], P.head hne = f ⟨0, by omega⟩ ∧
        P.IsChain G.Adj ∧ G.Adj (P.getLast hne) (f ⟨n % s, Nat.mod_lt _ (by omega)⟩) := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have htake : (List.finRange s).take 1 = [⟨0, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only; rw [htake, List.flatMap_singleton]
        refine ⟨hseg_ne _, hseg_head _, hseg_chain _, ?_⟩
        simpa [nxt] using hseg_last_adj ⟨0, by omega⟩
      · obtain ⟨hne_m, hhead_m, hchain_m, hlast_m⟩ := ih (by omega) (by omega)
        have htake : (List.finRange s).take (m + 1) =
            (List.finRange s).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only; rw [htake, List.flatMap_append, List.flatMap_singleton]
        set Pm := ((List.finRange s).take m).flatMap seg
        set sm := seg ⟨m, by omega⟩
        have hne_app : Pm ++ sm ≠ [] := List.append_ne_nil_of_left_ne_nil hne_m _
        refine ⟨hne_app, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne_m]; exact hhead_m
        · rw [List.isChain_append]
          refine ⟨hchain_m, hseg_chain _, ?_⟩
          intro a ha b hb
          have ha_eq : a = Pm.getLast hne_m := by
            rw [List.getLast?_eq_some_getLast hne_m] at ha; exact Option.some.inj ha.symm
          have hb_eq : b = sm.head (hseg_ne _) := by
            rw [List.head?_eq_some_head (hseg_ne _)] at hb; exact Option.some.inj hb.symm
          rw [ha_eq, hb_eq, hseg_head]
          simpa [Nat.mod_eq_of_lt (by omega : m < s)] using hlast_m
        · rw [List.getLast_append_of_ne_nil _ (hseg_ne _)]
          simpa [nxt] using hseg_last_adj ⟨m, by omega⟩
  obtain ⟨hL_ne, hL_head, hL_chain, hL_last⟩ := hpref s (le_refl s) (by omega)
  have htake_all : (List.finRange s).take s = List.finRange s := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hL_ne hL_head hL_chain hL_last
  have hL_len' : L.length = 2 ^ k := by omega
  have hL_wrap : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [hL_head]
    simpa [Nat.mod_self] using hL_last
  have hL_ge3 : 3 ≤ L.length := by omega
  obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_chain_list L hL_ne hL_ge3 hL_nd hL_chain hL_wrap
  exact hnopow ⟨k, u, cyc, by omega, hcyc, by omega⟩

/-- No non-triangle edge can connect two vertices in the same connected component of `T`. -/
theorem no_U_edge_within_T_component
    {V : Type*} {G T U : SimpleGraph V}
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ u v : V, T.Reachable u v → ¬ U.Adj u v := by
  intro u v hreach hU
  have hGuv : G.Adj u v := ((hUdef u v).1 hU).1
  have hnoT : ¬ T.Adj u v := by
    intro hT
    obtain ⟨t, hut, hvt⟩ := ((hTdef u v).1 hT).2
    exact ((hUdef u v).1 hU).2 t ⟨hut, hvt⟩
  have huv : u ≠ v := G.ne_of_adj hGuv
  have hTsub : ∀ a b, T.Adj a b → G.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hbz⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hbz.symm⟩,
      (hTdef z b).2 ⟨hbz.symm, a, haz.symm, hab.symm⟩⟩
  obtain ⟨r, _, hr2, _, hexp⟩ :=
    exists_detour_expanded_chain G T hTsub hTtri (hc4_to_or hc4) hreach
  have hr_ge2 : 2 ≤ r := hr2 hnoT huv
  obtain ⟨m, hm2, hlo, hhi⟩ := exists_pow2_in_interval (r + 1) (by omega)
  obtain ⟨M, hne, hlen, hh, hl, hnd, hch, _⟩ := hexp (2 ^ m - (r + 1)) (by omega)
  have hlen' : M.length = 2 ^ m := by omega
  have hwrap : G.Adj (M.getLast hne) (M.head hne) := by rw [hl, hh]; exact hGuv.symm
  have hge3 : 3 ≤ M.length := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  obtain ⟨w, c, hc, hclen⟩ := cycle_of_chain_list M hne hge3 hnd hch hwrap
  exact hnopow ⟨m, w, c, hm2, hc, by omega⟩

/-- At most one non-triangle edge connects any two distinct connected components of `T`. -/
theorem unique_U_edge_between_T_components
    {V : Type*} {G T U : SimpleGraph V}
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ u1 u2 v1 v2 : V,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
  intro u1 u2 v1 v2 hdisj hu12 hv12 hU1 hU2
  by_contra hnot
  have hG1 : G.Adj u1 v1 := ((hUdef u1 v1).1 hU1).1
  have hG2 : G.Adj u2 v2 := ((hUdef u2 v2).1 hU2).1
  have hTsub : ∀ a b, T.Adj a b → G.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hbz⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hbz.symm⟩,
      (hTdef z b).2 ⟨hbz.symm, a, haz.symm, hab.symm⟩⟩
  obtain ⟨r1, hr1_ne, _, _, hexp1⟩ :=
    exists_detour_expanded_chain G T hTsub hTtri (hc4_to_or hc4) hu12
  obtain ⟨r2, hr2_ne, _, _, hexp2⟩ :=
    exists_detour_expanded_chain G T hTsub hTtri (hc4_to_or hc4) hv12.symm
  have hs_pos : 1 ≤ r1 + r2 := by
    by_cases hu : u1 = u2
    · have hv : v1 ≠ v2 := fun h => hnot ⟨hu, h⟩
      have := hr2_ne hv.symm; omega
    · have := hr1_ne hu; omega
  obtain ⟨m, hm2, hlo, hhi⟩ := exists_pow2_in_interval (r1 + r2 + 2) (by omega)
  let delta := 2 ^ m - (r1 + r2 + 2)
  have hdelta_le : delta ≤ r1 + r2 := by omega
  let k1 := min delta r1
  let k2 := delta - k1
  have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
  have hk2 : k2 ≤ r2 := by omega
  obtain ⟨M1, hne1, hlen1, hh1, hl1, hnd1, hch1, hrch1⟩ := hexp1 k1 hk1
  obtain ⟨M2, hne2, hlen2, hh2, hl2, hnd2, hch2, hrch2⟩ := hexp2 k2 hk2
  have hne12 : M1 ++ M2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hlen12 : (M1 ++ M2).length = 2 ^ m := by
    rw [List.length_append, hlen1, hlen2]; omega
  have hnd12 : (M1 ++ M2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => ?_⟩
    subst hxy
    exact hdisj ((hrch1 x hx1).trans ((hv12.trans (hrch2 x hx2)).symm))
  have hch12 : (M1 ++ M2).IsChain G.Adj := by
    refine append_chain_list hne1 hne2 hch1 hch2 ?_
    rw [hl1, hh2]; exact hG2
  have hwrap : G.Adj ((M1 ++ M2).getLast hne12) ((M1 ++ M2).head hne12) := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hl2, hh1]
    exact hG1.symm
  have hge3 : 3 ≤ (M1 ++ M2).length := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  obtain ⟨w, c, hc, hclen⟩ := cycle_of_chain_list (M1 ++ M2) hne12 hge3 hnd12 hch12 hwrap
  exact hnopow ⟨m, w, c, hm2, hc, by omega⟩

private lemma third_of_is3Clique {α : Type*} [DecidableEq α] {H : SimpleGraph α} {s : Finset α}
    (hs : H.IsNClique 3 s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c : α, s = {a, b, c} ∧ H.Adj a c ∧ H.Adj b c := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hone : ((s.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hs.card_eq]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hone
  have heq : s = {a, b, c} := by
    calc s = insert a (s.erase a) := (Finset.insert_erase ha).symm
      _ = insert a (insert b ((s.erase a).erase b)) := by rw [Finset.insert_erase hb']
      _ = {a, b, c} := by rw [hc]
  have htr := SimpleGraph.is3Clique_triple_iff.mp (heq ▸ hs)
  exact ⟨c, heq, htr.2.1, htr.2.2⟩

private lemma deg3_T_U_structure
    {V : Type*} {G T U : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hdeg3 : ∀ v : V, G.degree v = 3 →
      ∃ a b u : V, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧ G.degree u = 3)
    {v : V} (hv3 : G.degree v = 3) :
    T.degree v = 2 ∧ ∃ u : V, U.Adj v u ∧ G.degree u = 3 ∧ ∀ w : V, U.Adj v w → w = u := by
  classical
  obtain ⟨a, b, u, hab, hua, hub, hva, hvb, habG, hvu, hN, hno_vt, hdu3⟩ := hdeg3 v hv3
  have hTva : T.Adj v a := (hTdef v a).2 ⟨hva, b, hvb, habG⟩
  have hTvb : T.Adj v b := (hTdef v b).2 ⟨hvb, a, hva, habG.symm⟩
  have hUvu : U.Adj v u := (hUdef v u).2 ⟨hvu, hno_vt⟩
  have hNT : T.neighborFinset v = {a, b} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hTw
      have hGw : G.Adj v w := ((hTdef v w).1 hTw).1
      rcases hN w hGw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        obtain ⟨t, hvt, hut⟩ := ((hTdef v w).1 hTw).2
        exact hno_vt t ⟨hvt, hut⟩
    · rintro (rfl | rfl)
      · exact hTva
      · exact hTvb
  have hTdeg : T.degree v = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNT, Finset.card_pair hab]
  refine ⟨hTdeg, u, hUvu, hdu3, ?_⟩
  intro w hUw
  have hGw : G.Adj v w := ((hUdef v w).1 hUw).1
  have hno_w := ((hUdef v w).1 hUw).2
  rcases hN w hGw with rfl | rfl | rfl
  · exact (hno_w b ⟨hvb, habG⟩).elim
  · exact (hno_w a ⟨hva, habG.symm⟩).elim
  · rfl

private lemma deg4_T_U_structure
    {V : Type*} {G T U : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hdeg4 : ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d))
    {v : V} (hv4 : G.degree v = 4) :
    T.degree v = 4 ∧ ∀ w : V, ¬ U.Adj v w := by
  classical
  obtain ⟨a, b, c, d, _, _, _, _, _, _, hva, hvb, hvc, hvd, habG, hcdG, _, _, _, _, hN⟩ :=
    hdeg4 v hv4
  have hall_T : ∀ w : V, G.Adj v w → T.Adj v w := by
    intro w hvw
    rcases hN w hvw with rfl | rfl | rfl | rfl
    · exact (hTdef v w).2 ⟨hva, b, hvb, habG⟩
    · exact (hTdef v w).2 ⟨hvb, a, hva, habG.symm⟩
    · exact (hTdef v w).2 ⟨hvc, d, hvd, hcdG⟩
    · exact (hTdef v w).2 ⟨hvd, c, hvc, hcdG.symm⟩
  have hNT : T.neighborFinset v = G.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ((hTdef v w).1 h).1, hall_T w⟩
  refine ⟨?_, ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hNT,
      SimpleGraph.card_neighborFinset_eq_degree, hv4]
  · intro w hUw
    have hGw : G.Adj v w := ((hUdef v w).1 hUw).1
    obtain ⟨t, hvt, hwt⟩ := ((hTdef v w).1 (hall_T w hGw)).2
    exact ((hUdef v w).1 hUw).2 t ⟨hvt, hwt⟩

private lemma component_counts
    {V : Type*} {G T U : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 4)
    (hdeg3 : ∀ v : V, G.degree v = 3 →
      ∃ a b u : V, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧ G.degree u = 3)
    (hdeg4 : ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d))
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (B : T.ConnectedComponent) [Fintype ↥B] [DecidableRel B.toSimpleGraph.Adj] :
    let TB := B.toSimpleGraph
    let t := (TB.cliqueFinset 3).card
    let p := (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card
    let b := (Finset.univ.filter (fun x : ↥B => G.degree x.val = 4)).card
    1 ≤ t ∧ Fintype.card ↥B = 2 * t + 1 ∧ p = t + 2 ∧ b = t - 1 ∧
      Fintype.card ↥B + 3 = 2 * p ∧ 3 ≤ p ∧
      ((∃ x : ↥B, G.degree x.val = 4) → 4 ≤ p) := by
  classical
  let TB : SimpleGraph ↥B := B.toSimpleGraph
  let tris := TB.cliqueFinset 3
  let t := tris.card
  let P := Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)
  let B4 := Finset.univ.filter (fun x : ↥B => G.degree x.val = 4)
  let p := P.card
  let b := B4.card
  change 1 ≤ t ∧ Fintype.card ↥B = 2 * t + 1 ∧ p = t + 2 ∧ b = t - 1 ∧
    Fintype.card ↥B + 3 = 2 * p ∧ 3 ≤ p ∧
    ((∃ x : ↥B, G.degree x.val = 4) → 4 ≤ p)
  have hPB_disj : Disjoint P B4 := by
    rw [Finset.disjoint_filter]
    intro x _ h3 h4
    omega
  have hPB_union : P ∪ B4 = Finset.univ := by
    ext x
    simp only [P, B4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hdeg x.val
  have hcard_split : p + b = Fintype.card ↥B := by
    calc p + b = (P ∪ B4).card := (Finset.card_union_of_disjoint hPB_disj).symm
      _ = Finset.univ.card := by rw [hPB_union]
      _ = Fintype.card ↥B := Finset.card_univ
  have hTB_deg : ∀ x : ↥B, TB.degree x = T.degree x.val := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hyB : y ∈ B.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hxB : T.connectedComponentMk x.val = B :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff B x.val).1 x.property
        rw [← hxB, SimpleGraph.ConnectedComponent.eq]
        exact hy.symm.reachable
      exact ⟨⟨y, hyB⟩, (SimpleGraph.mem_neighborFinset TB x ⟨y, hyB⟩).2 hy, rfl⟩
  have hsum_deg : ∑ x : ↥B, TB.degree x = 2 * p + 4 * b := by
    have hsplit : ∑ x : ↥B, TB.degree x =
        (∑ x ∈ P, TB.degree x) + (∑ x ∈ B4, TB.degree x) := by
      rw [← Finset.sum_union hPB_disj, hPB_union]
    rw [hsplit]
    have hPsum : ∑ x ∈ P, TB.degree x = 2 * p := by
      have hcongr : ∑ x ∈ P, TB.degree x = ∑ _x ∈ P, 2 := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [hTB_deg x]
        exact (deg3_T_U_structure hTdef hUdef hdeg3 (Finset.mem_filter.mp hx).2).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hB4sum : ∑ x ∈ B4, TB.degree x = 4 * b := by
      have hcongr : ∑ x ∈ B4, TB.degree x = ∑ _x ∈ B4, 4 := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [hTB_deg x]
        exact (deg4_T_U_structure hTdef hUdef hdeg4 (Finset.mem_filter.mp hx).2).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hPsum, hB4sum]
  have htri_uniq : ∀ s1 s2 : Finset ↥B, TB.IsNClique 3 s1 → TB.IsNClique 3 s2 →
      ∀ x y : ↥B, x ≠ y → x ∈ s1 → y ∈ s1 → x ∈ s2 → y ∈ s2 → s1 = s2 := by
    intro s1 s2 hs1 hs2 x y hxy hx1 hy1 hx2 hy2
    obtain ⟨c1, heq1, hxc1, hyc1⟩ := third_of_is3Clique hs1 hx1 hy1 hxy
    obtain ⟨c2, heq2, hxc2, hyc2⟩ := third_of_is3Clique hs2 hx2 hy2 hxy
    have hval_ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hGxc1 : G.Adj x.val c1.val := ((hTdef _ _).1 hxc1).1
    have hGyc1 : G.Adj y.val c1.val := ((hTdef _ _).1 hyc1).1
    have hGxc2 : G.Adj x.val c2.val := ((hTdef _ _).1 hxc2).1
    have hGyc2 : G.Adj y.val c2.val := ((hTdef _ _).1 hyc2).1
    have hc_eq : c1 = c2 := Subtype.ext (hc4 x.val y.val c1.val c2.val hval_ne hGxc1 hGyc1 hGxc2 hGyc2)
    rw [heq1, heq2, hc_eq]
  have htri_verts : ∀ s : tris,
      ∃ a b c : ↥B, TB.Adj a b ∧ TB.Adj a c ∧ TB.Adj b c ∧ s.val = {a, b, c} := by
    intro s
    exact SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp s.property)
  choose ta tb tc htab htac htbc hteq using htri_verts
  have htri_ne_ab : ∀ s : tris, ta s ≠ tb s := fun s => TB.ne_of_adj (htab s)
  have htri_ne_ac : ∀ s : tris, ta s ≠ tc s := fun s => TB.ne_of_adj (htac s)
  have htri_ne_bc : ∀ s : tris, tb s ≠ tc s := fun s => TB.ne_of_adj (htbc s)
  let triEdges : tris → Finset (Sym2 ↥B) := fun s =>
    {s(ta s, tb s), s(ta s, tc s), s(tb s, tc s)}
  have htriEdges_card : ∀ s : tris, (triEdges s).card = 3 := by
    intro s
    have h12 : s(ta s, tb s) ≠ s(ta s, tc s) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hbc⟩ | ⟨hac, _⟩
      · exact htri_ne_bc s hbc
      · exact htri_ne_ac s hac
    have h13 : s(ta s, tb s) ≠ s(tb s, tc s) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact htri_ne_ab s hab
      · exact htri_ne_ac s hac
    have h23 : s(ta s, tc s) ≠ s(tb s, tc s) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact htri_ne_ab s hab
      · exact htri_ne_ac s hac
    dsimp only [triEdges]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have htriEdges_mem_verts : ∀ (s : tris) {x y : ↥B},
      s(x, y) ∈ triEdges s → x ≠ y ∧ x ∈ s.val ∧ y ∈ s.val := by
    intro s x y hmem
    dsimp only [triEdges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
    rw [hteq s]
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨htri_ne_ab s, by simp, by simp⟩
    · exact ⟨(htri_ne_ab s).symm, by simp, by simp⟩
    · exact ⟨htri_ne_ac s, by simp, by simp⟩
    · exact ⟨(htri_ne_ac s).symm, by simp, by simp⟩
    · exact ⟨htri_ne_bc s, by simp, by simp⟩
    · exact ⟨(htri_ne_bc s).symm, by simp, by simp⟩
  have htriEdges_disj : ∀ s1 s2 : tris, ∀ e : Sym2 ↥B,
      e ∈ triEdges s1 → e ∈ triEdges s2 → s1 = s2 := by
    intro s1 s2 e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hx1, hy1⟩ := htriEdges_mem_verts s1 he1
      obtain ⟨_, hx2, hy2⟩ := htriEdges_mem_verts s2 he2
      exact Subtype.ext (htri_uniq s1.val s2.val
        (SimpleGraph.mem_cliqueFinset_iff.mp s1.property)
        (SimpleGraph.mem_cliqueFinset_iff.mp s2.property)
        x y hxy hx1 hy1 hx2 hy2)
  have hTB_edges_eq : TB.edgeFinset = tris.attach.biUnion triEdges := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion, Finset.mem_attach, true_and]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro hxy
        have hTxy : T.Adj x.val y.val := hxy
        obtain ⟨hGxy, z, hGxz, hGyz⟩ := (hTdef x.val y.val).1 hTxy
        have hTxz : T.Adj x.val z := (hTdef x.val z).2 ⟨hGxz, y.val, hGxy, hGyz.symm⟩
        have hTyz : T.Adj y.val z := (hTdef y.val z).2 ⟨hGyz, x.val, hGxy.symm, hGxz.symm⟩
        have hzB : z ∈ B.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          have hxB : T.connectedComponentMk x.val = B :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff B x.val).1 x.property
          rw [← hxB, SimpleGraph.ConnectedComponent.eq]
          exact hTxz.symm.reachable
        let z' : ↥B := ⟨z, hzB⟩
        have hcl : TB.IsNClique 3 {x, y, z'} :=
          SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hTxz, hTyz⟩
        let s : tris := ⟨{x, y, z'}, SimpleGraph.mem_cliqueFinset_iff.mpr hcl⟩
        refine ⟨s, ?_⟩
        have hx_in : x ∈ ({ta s, tb s, tc s} : Finset ↥B) := by
          rw [← hteq s]; simp [s]
        have hy_in : y ∈ ({ta s, tb s, tc s} : Finset ↥B) := by
          rw [← hteq s]; simp [s]
        have hxy_ne : x ≠ y := TB.ne_of_adj hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
        dsimp only [triEdges]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        rcases hx_in with hx | hx | hx <;> rcases hy_in with hy | hy | hy
        · exact (hxy_ne (hx.trans hy.symm)).elim
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hx, hy⟩))
        · exact Or.inl (Or.inr ⟨hx, hy⟩)
        · exact (hxy_ne (hx.trans hy.symm)).elim
        · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hx, hy⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
        · exact (hxy_ne (hx.trans hy.symm)).elim
      · rintro ⟨s, hs⟩
        dsimp only [triEdges] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hs
        rcases hs with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact htab s
        · exact (htab s).symm
        · exact htac s
        · exact (htac s).symm
        · exact htbc s
        · exact (htbc s).symm
  have hTB_edges_card : TB.edgeFinset.card = 3 * t := by
    rw [hTB_edges_eq, Finset.card_biUnion]
    · simp only [htriEdges_card, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
      rfl
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hne (htriEdges_disj s1 s2 e he1 he2)
  let del : Finset (Sym2 ↥B) := tris.attach.image (fun s => s(ta s, tb s))
  have hdel_sub : del ⊆ TB.edgeFinset := by
    intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact TB.mem_edgeFinset.mpr (htab s)
  have hdel_inj : Function.Injective (fun s : tris => s(ta s, tb s)) := by
    intro s1 s2 heq
    dsimp only at heq
    have h1 : s(ta s1, tb s1) ∈ triEdges s1 := by simp [triEdges]
    have h2 : s(ta s1, tb s1) ∈ triEdges s2 := by rw [heq]; simp [triEdges]
    exact htriEdges_disj s1 s2 _ h1 h2
  have hdel_card : del.card = t := by
    dsimp only [del]
    rw [Finset.card_image_of_injective _ hdel_inj, Finset.card_attach]
  let K : SimpleGraph ↥B := TB.deleteEdges (del : Set (Sym2 ↥B))
  have hK_edges_card : K.edgeFinset.card = 2 * t := by
    have hrem : K.edgeFinset.card + del.card = TB.edgeFinset.card := by
      dsimp only [K]
      rw [SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_add_card_eq_card hdel_sub]
    omega
  have hK_conn : K.Connected := by
    have hTB_conn : TB.Connected := B.connected_toSimpleGraph
    have : Nonempty ↥B := hTB_conn.nonempty
    refine SimpleGraph.Connected.mk ?_
    have hedge_reach : ∀ x y : ↥B, TB.Adj x y → K.Reachable x y := by
      intro x y hxy
      by_cases hmem : s(x, y) ∈ del
      · obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.mp hmem
        have hnot_ac : s(ta s, tc s) ∉ del := by
          intro h
          obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp h
          have heq_s : s = s' := htriEdges_disj s s' s(ta s, tc s)
            (by simp [triEdges]) (by rw [← hs']; simp [triEdges])
          subst heq_s
          rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨_, hbc⟩ | ⟨hac, _⟩
          · exact htri_ne_bc s hbc
          · exact htri_ne_ac s hac
        have hnot_cb : s(tc s, tb s) ∉ del := by
          intro h
          obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp h
          have hmem_cb : s(tc s, tb s) ∈ triEdges s := by
            dsimp only [triEdges]
            rw [Sym2.eq_swap]
            simp
          have heq_s : s = s' := htriEdges_disj s s' s(tc s, tb s)
            hmem_cb (by rw [← hs']; simp [triEdges])
          subst heq_s
          rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨hac, _⟩ | ⟨hab, _⟩
          · exact htri_ne_ac s hac
          · exact htri_ne_ab s hab
        have hKac : K.Adj (ta s) (tc s) :=
          SimpleGraph.deleteEdges_adj.mpr ⟨htac s, hnot_ac⟩
        have hKcb : K.Adj (tc s) (tb s) :=
          SimpleGraph.deleteEdges_adj.mpr ⟨(htbc s).symm, hnot_cb⟩
        have hKab : K.Reachable (ta s) (tb s) := hKac.reachable.trans hKcb.reachable
        rw [Sym2.eq_iff] at hs_eq
        rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hKab
        · exact hKab.symm
      · exact (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hmem⟩).reachable
    intro u v
    obtain ⟨w⟩ := hTB_conn.preconnected u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hedge_reach _ _ hadj).trans ih
  have hK_acyc : K.IsAcyclic := by
    intro v p hp
    let ι : K →g T :=
      { toFun := Subtype.val
        map_rel' := fun h => h.1 }
    have hpT : (p.map ι).IsCycle := hp.map Subtype.val_injective
    have hlen3 : p.length = 3 := by
      have h := no_cycle_ge_four_in_T hc4 hTdef hnopow (p.map ι) hpT
      simpa using h
    cases p with
    | nil => simp at hlen3
    | cons h1 q1 =>
      cases q1 with
      | nil => simp at hlen3
      | cons h2 q2 =>
        cases q2 with
        | nil => simp at hlen3
        | cons h3 q3 =>
          cases q3 with
          | cons _ _ => simp at hlen3
          | nil =>
            rename_i u1 u2
            have hTB1 : TB.Adj v u1 := h1.1
            have hTB2 : TB.Adj u1 u2 := h2.1
            have hTB3 : TB.Adj u2 v := h3.1
            have hcl : TB.IsNClique 3 {v, u1, u2} :=
              SimpleGraph.is3Clique_triple_iff.mpr ⟨hTB1, hTB3.symm, hTB2⟩
            let s : tris := ⟨{v, u1, u2}, SimpleGraph.mem_cliqueFinset_iff.mpr hcl⟩
            have hta_in : ta s ∈ ({v, u1, u2} : Finset ↥B) := by
              change ta s ∈ s.val; rw [hteq s]; simp
            have htb_in : tb s ∈ ({v, u1, u2} : Finset ↥B) := by
              change tb s ∈ s.val; rw [hteq s]; simp
            have hdel_ab : s(ta s, tb s) ∈ del :=
              Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩
            have hnotK : ¬ K.Adj (ta s) (tb s) :=
              fun h => (SimpleGraph.deleteEdges_adj.mp h).2 hdel_ab
            have hne_ab : ta s ≠ tb s := htri_ne_ab s
            simp only [Finset.mem_insert, Finset.mem_singleton] at hta_in htb_in
            rcases hta_in with ha | ha | ha <;> rcases htb_in with hb | hb | hb
            · exact hne_ab (ha.trans hb.symm)
            · exact hnotK (ha ▸ hb ▸ h1)
            · exact hnotK (ha ▸ hb ▸ h3.symm)
            · exact hnotK (ha ▸ hb ▸ h1.symm)
            · exact hne_ab (ha.trans hb.symm)
            · exact hnotK (ha ▸ hb ▸ h2)
            · exact hnotK (ha ▸ hb ▸ h3)
            · exact hnotK (ha ▸ hb ▸ h2.symm)
            · exact hne_ab (ha.trans hb.symm)
  have hK_tree : K.IsTree := SimpleGraph.IsTree.mk hK_conn hK_acyc
  have htree_card : K.edgeFinset.card + 1 = Fintype.card ↥B := hK_tree.card_edgeFinset
  have hcard_eq : Fintype.card ↥B = 2 * t + 1 := by omega
  have hhand : 2 * p + 4 * b = 6 * t := by
    have hsum := TB.sum_degrees_eq_twice_card_edges
    rw [hsum_deg, hTB_edges_card] at hsum
    omega
  have ht_pos : 1 ≤ t := by
    obtain ⟨v0, hv0⟩ := B.nonempty_supp
    have hpos : 0 < Fintype.card ↥B := Fintype.card_pos_iff.mpr ⟨⟨v0, hv0⟩⟩
    have hdeg_ge2 : 2 ≤ TB.degree ⟨v0, hv0⟩ := by
      rw [hTB_deg ⟨v0, hv0⟩]
      rcases hdeg v0 with hv3 | hv4
      · rw [(deg3_T_U_structure hTdef hUdef hdeg3 hv3).1]
      · rw [(deg4_T_U_structure hTdef hUdef hdeg4 hv4).1]; omega
    have hle_sum : TB.degree ⟨v0, hv0⟩ ≤ ∑ x : ↥B, TB.degree x :=
      Finset.single_le_sum (f := fun x : ↥B => TB.degree x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    omega
  refine ⟨ht_pos, hcard_eq, by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨x, hx4⟩
  have hb_pos : 1 ≤ b := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4⟩⟩
  omega

/-- Concatenating `m ≥ 1` component-internal detour chains along a simple sequence of `m`
distinct components yields a single `Nodup` chain in `G` of length `m + (∑ r_i) + delta`. -/
private lemma concat_segments_chain
    {V W : Type*} {G : SimpleGraph V}
    (supp : W → Set V)
    (hdisj : ∀ {A C : W}, A ≠ C → ∀ x, x ∈ supp A → x ∉ supp C)
    (B : ℕ → W) (u v : ℕ → V) (r : ℕ → ℕ) :
    ∀ (m : ℕ), 1 ≤ m →
      (∀ i j, i < m → j < m → B i = B j → i = j) →
      (∀ i, i + 1 < m → G.Adj (v i) (u (i + 1))) →
      (∀ i, i < m → ∀ k : ℕ, k ≤ r i →
        ∃ (M : List V) (hne : M ≠ []),
          M.length = r i + 1 + k ∧ M.head hne = u i ∧ M.getLast hne = v i ∧
          M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ supp (B i)) →
      ∀ (delta : ℕ), delta ≤ ∑ i ∈ Finset.range m, r i →
        ∃ (M : List V) (hne : M ≠ []),
          M.length = m + (∑ i ∈ Finset.range m, r i) + delta ∧
          M.head hne = u 0 ∧ M.getLast hne = v (m - 1) ∧
          M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, ∃ i < m, x ∈ supp (B i) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ hBinj hstep hexp delta hdelta
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hdelta ⊢
      obtain ⟨M, hne, hlen, hh, hl, hnd, hch, hmem⟩ := hexp 0 (by omega) delta hdelta
      exact ⟨M, hne, by omega, hh, hl, hnd, hch, fun x hx => ⟨0, by omega, hmem x hx⟩⟩
    · have hm1 : 1 ≤ m := by omega
      have hsum_split : ∑ i ∈ Finset.range (m + 1), r i = (∑ i ∈ Finset.range m, r i) + r m :=
        Finset.sum_range_succ r m
      let d1 : ℕ := min delta (∑ i ∈ Finset.range m, r i)
      let d2 : ℕ := delta - d1
      have hd1 : d1 ≤ ∑ i ∈ Finset.range m, r i := Nat.min_le_right _ _
      have hd2 : d2 ≤ r m := by omega
      obtain ⟨M1, hne1, hlen1, hh1, hl1, hnd1, hch1, hmem1⟩ := ih hm1
        (fun i j hi hj h => hBinj i j (by omega) (by omega) h)
        (fun i hi => hstep i (by omega))
        (fun i hi => hexp i (by omega))
        d1 hd1
      obtain ⟨M2, hne2, hlen2, hh2, hl2, hnd2, hch2, hmem2⟩ := hexp m (by omega) d2 hd2
      have hne : M1 ++ M2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
      refine ⟨M1 ++ M2, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hlen1, hlen2, hsum_split]; omega
      · rw [List.head_append_of_ne_nil hne1, hh1]
      · rw [List.getLast_append_of_ne_nil _ hne2, hl2]; rfl
      · rw [List.nodup_append]
        refine ⟨hnd1, hnd2, fun x hx1 y hy2 hxy => ?_⟩
        subst hxy
        obtain ⟨i, hi, hxi⟩ := hmem1 x hx1
        have hBne : B i ≠ B m := fun h => by have := hBinj i m (by omega) (by omega) h; omega
        exact hdisj hBne x hxi (hmem2 x hy2)
      · refine append_chain_list hne1 hne2 hch1 hch2 ?_
        rw [hl1, hh2]
        have h := hstep (m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at h
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨i, hi, hxi⟩ := hmem1 x hx1
          exact ⟨i, by omega, hxi⟩
        · exact ⟨m, by omega, hmem2 x hx2⟩

/-- Dirac's theorem for `n = 6`: every 6-vertex simple graph with `minDegree ≥ 3`
contains a Hamiltonian 6-cycle. -/
private lemma exists_cycle6_of_card6_minDeg3
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hcard : Fintype.card W = 6) (hmin : 3 ≤ Q.minDegree) :
    ∃ (w : W) (c : Q.Walk w w), c.IsCycle ∧ c.length = 6 := by
  classical
  have hdeg : ∀ v : W, 3 ≤ Q.degree v := fun v => hmin.trans (Q.minDegree_le_degree v)
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hex_len : ∃ k : ℕ, ∃ L : List W, L.length = k ∧ L.Nodup ∧ L.IsChain Q.Adj := by
    obtain ⟨v0⟩ := hneW
    exact ⟨1, [v0], rfl, List.nodup_singleton v0, List.isChain_singleton v0⟩
  have hbound : ∀ k : ℕ, (∃ L : List W, L.length = k ∧ L.Nodup ∧ L.IsChain Q.Adj) → k ≤ 6 := by
    rintro k ⟨L, rfl, hnd, _⟩
    have := hnd.length_le_card
    omega
  -- Pick maximum path length k in {1..6}
  let P : ℕ → Prop := fun k => ∃ L : List W, L.length = k ∧ L.Nodup ∧ L.IsChain Q.Adj
  have hex_max : ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
    let S : Finset ℕ := (Finset.range 7).filter P
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := hex_len
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound k hk; omega), hk⟩⟩
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image id hSne
    refine ⟨k, (Finset.mem_filter.mp hkS).2, fun m hm => ?_⟩
    exact hkmax m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound m hm; omega), hm⟩)
  obtain ⟨k, ⟨L, hLlen, hLnd, hLch⟩, hmax⟩ := hex_max
  have hk_le6 : k ≤ 6 := hbound k ⟨L, hLlen, hLnd, hLch⟩
  -- Every neighbor of L.head and L.getLast must lie in L.
  have hhead_in : ∀ (hne : L ≠ []) (x : W), Q.Adj x (L.head hne) → x ∈ L := by
    intro hne x hx
    by_contra hnot
    have hnd' : (x :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hLnd⟩
    have hch' : (x :: L).IsChain Q.Adj := by
      cases L with
      | nil => exact (hne rfl).elim
      | cons a as => exact List.isChain_cons_cons.mpr ⟨hx, hLch⟩
    have hle := hmax (k + 1) ⟨x :: L, by simp [hLlen], hnd', hch'⟩
    omega
  have hlast_in : ∀ (hne : L ≠ []) (x : W), Q.Adj (L.getLast hne) x → x ∈ L := by
    intro hne x hx
    by_contra hnot
    have hnd' : (L ++ [x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnd, List.nodup_singleton x, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton.mp hb] at hab; exact hnot (hab ▸ ha)
    have hch' : (L ++ [x]).IsChain Q.Adj :=
      append_chain_list hne (List.cons_ne_nil x []) hLch (List.isChain_singleton x) hx
    have hle := hmax (k + 1) ⟨L ++ [x], by simp [hLlen], hnd', hch'⟩
    omega
  have hk_ge4 : 4 ≤ k := by
    by_contra hlt
    have hk_pos : 1 ≤ k := by
      obtain ⟨v0⟩ := hneW
      exact hmax 1 ⟨[v0], rfl, List.nodup_singleton v0, List.isChain_singleton v0⟩
    have hne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
    let a := L.head hne
    have hsub : Q.neighborFinset a ⊆ L.toFinset.erase a := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨hx.ne.symm, List.mem_toFinset.mpr (hhead_in hne x hx.symm)⟩
    have hc1 := Finset.card_le_card hsub
    have ha_mem : a ∈ L.toFinset := List.mem_toFinset.mpr (List.head_mem hne)
    have hc2 : (L.toFinset.erase a).card = L.toFinset.card - 1 := Finset.card_erase_of_mem ha_mem
    have hc3 : L.toFinset.card = k := by rw [List.toFinset_card_of_nodup hLnd, hLlen]
    have hd := hdeg a
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc1
    omega
  -- Helper: from a cycle of length k < 6, extend to a path of length k + 1 (contradicting hmax).
  have hno_short_cyc : ∀ (C : List W), C.length = k → k < 6 →
      C.Nodup → C.IsChain Q.Adj → (∀ hne : C ≠ [], Q.Adj (C.getLast hne) (C.head hne)) → False := by
    intro C hClen hk6 hCnd hCch hCwrap
    have hCcard : C.toFinset.card = k := by rw [List.toFinset_card_of_nodup hCnd, hClen]
    have hex_z : ∃ z : W, z ∉ C := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset W) ⊆ C.toFinset := fun x _ => List.mem_toFinset.mpr (hall x)
      have := Finset.card_le_card hsub; rw [Finset.card_univ, hcard, hCcard] at this; omega
    obtain ⟨z, hzC⟩ := hex_z
    -- z has degree >= 3 and at most 6 - k - 1 <= 1 vertices outside C ∪ {z}, so z has a neighbor in C.
    have hex_nbr : ∃ y ∈ C, Q.Adj z y := by
      by_contra hno; push Not at hno
      have hsub : Q.neighborFinset z ⊆ Finset.univ \ (C.toFinset ∪ {z}) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, fun h => h.elim (fun h1 => hno y (List.mem_toFinset.mp h1) hy)
          (fun h2 => hy.ne.symm h2)⟩
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdisj : Disjoint C.toFinset ({z} : Finset W) :=
        Finset.disjoint_singleton_right.mpr (by rwa [List.mem_toFinset])
      have huc : (C.toFinset ∪ {z}).card = k + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hCcard, Finset.card_singleton]
      have hsc : (Finset.univ \ (C.toFinset ∪ {z})).card = 6 - (k + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, huc]
      have hd := hdeg z; omega
    obtain ⟨y, hyC, hzy⟩ := hex_nbr
    obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hyC
    -- Rotate C to start at y = C[i]: R = C.drop i ++ C.take i
    let R := C.drop i ++ C.take i
    have hRlen : R.length = k := by simp [R, hClen]; omega
    have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
    have hRhead : R.head hRne = y := by
      have hdn : C.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [List.head_append_of_ne_nil hdn, drop_head_eq hi hdn, hyi]
    have hRperm : R.Perm C := List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hRnd : R.Nodup := hRperm.nodup_iff.mpr hCnd
    have hRch : R.IsChain Q.Adj := by
      by_cases hi0 : i = 0
      · subst hi0; simpa [R] using hCch
      · have hdn : C.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        have htn : C.take i ≠ [] := by
          intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
        have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen; omega
        have htake_head : (C.take i).head htn = C.head hCne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
        refine append_chain_list hdn htn (isChain_drop hCch i) (isChain_take hCch i) ?_
        rw [drop_getLast_eq hi hdn hCne, htake_head]
        exact hCwrap hCne
    have hzR : z ∉ R := fun h => hzC (hRperm.mem_iff.mp h)
    have hch' : (z :: R).IsChain Q.Adj := by
      cases hR : R with
      | nil => exact (hRne hR).elim
      | cons r rs =>
        have hry : r = y := by simpa [hR] using hRhead
        have hrc : (r :: rs).IsChain Q.Adj := hR ▸ hRch
        exact List.isChain_cons_cons.mpr ⟨hry ▸ hzy, hrc⟩
    have hle := hmax (k + 1) ⟨z :: R, by simp [hRlen], List.nodup_cons.mpr ⟨hzR, hRnd⟩, hch'⟩
    omega
  -- Now case-split on k ∈ {4, 5, 6}!
  have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 4: L = [a0, a1, a2, a3]
    rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hLlen
    have hne : [a0, a1, a2, a3] ≠ [] := List.cons_ne_nil _ _
    have ha0_adj : Q.Adj a3 a0 := by
      by_contra hna
      have hsub : Q.neighborFinset a0 ⊆ {a1, a2} := by
        intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
        have hm := hhead_in hne x hx.symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with rfl | rfl | rfl | rfl
        · exact (Q.loopless.irrefl _ hx).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hna hx.symm).elim
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have := Finset.card_le_two (a := a1) (b := a2); have := hdeg a0; omega
    exact (hno_short_cyc [a0, a1, a2, a3] rfl (by omega) hLnd hLch (fun _ => ha0_adj)).elim
  · -- k = 5: L = [a0, a1, a2, a3, a4]
    rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hLlen
    have hne : [a0, a1, a2, a3, a4] ≠ [] := List.cons_ne_nil _ _
    by_cases h40 : Q.Adj a4 a0
    · exact (hno_short_cyc [a0, a1, a2, a3, a4] rfl (by omega) hLnd hLch (fun _ => h40)).elim
    · -- a0 adjacent to all of {a1, a2, a3} and a4 adjacent to all of {a1, a2, a3}
      have ha0_all : Q.Adj a0 a2 := by
        by_contra hna
        have hsub : Q.neighborFinset a0 ⊆ {a1, a3} := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          have hm := hhead_in hne x hx.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact (Q.loopless.irrefl _ hx).elim
          · exact Or.inl rfl
          · exact (hna hx).elim
          · exact Or.inr rfl
          · exact (h40 hx.symm).elim
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := Finset.card_le_two (a := a1) (b := a3); have := hdeg a0; omega
      have ha4_all : Q.Adj a4 a1 := by
        by_contra hna
        have hsub : Q.neighborFinset a4 ⊆ {a2, a3} := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
          have hm := hlast_in hne x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact (h40 hx).elim
          · exact (hna hx).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (Q.loopless.irrefl _ hx).elim
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := Finset.card_le_two (a := a2) (b := a3); have := hdeg a4; omega
      have he01 : Q.Adj a0 a1 := hLch.getElem 0 (by simp)
      have he23 : Q.Adj a2 a3 := hLch.getElem 2 (by simp)
      have he34 : Q.Adj a3 a4 := hLch.getElem 3 (by simp)
      have hCnd : [a0, a1, a4, a3, a2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hLnd ⊢
        tauto
      have hCch : [a0, a1, a4, a3, a2].IsChain Q.Adj := by
        simp [he01, ha4_all.symm, he34.symm, he23.symm]
      exact (hno_short_cyc [a0, a1, a4, a3, a2] rfl (by omega) hCnd hCch (fun _ => ha0_all.symm)).elim
  · -- k = 6: L = [a0, a1, a2, a3, a4, a5]
    rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hLlen
    have hne : [a0, a1, a2, a3, a4, a5] ≠ [] := List.cons_ne_nil _ _
    have he01 : Q.Adj a0 a1 := hLch.getElem 0 (by simp)
    have he12 : Q.Adj a1 a2 := hLch.getElem 1 (by simp)
    have he23 : Q.Adj a2 a3 := hLch.getElem 2 (by simp)
    have he34 : Q.Adj a3 a4 := hLch.getElem 3 (by simp)
    have he45 : Q.Adj a4 a5 := hLch.getElem 4 (by simp)
    by_cases h50 : Q.Adj a5 a0
    · exact cycle_of_chain_list [a0, a1, a2, a3, a4, a5] hne (by simp) hLnd hLch h50
    · -- Check the 3 Dirac crossover pairs: (a5~a1 ∧ a0~a2), (a5~a2 ∧ a0~a3), (a5~a3 ∧ a0~a4)
      by_cases h1 : Q.Adj a5 a1 ∧ Q.Adj a0 a2
      · have hnd' : [a0, a1, a5, a4, a3, a2].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hLnd ⊢
          tauto
        have hch' : [a0, a1, a5, a4, a3, a2].IsChain Q.Adj := by
          simp [he01, h1.1.symm, he45.symm, he34.symm, he23.symm]
        exact cycle_of_chain_list [a0, a1, a5, a4, a3, a2] (List.cons_ne_nil _ _) (by simp)
          hnd' hch' h1.2.symm
      · by_cases h2 : Q.Adj a5 a2 ∧ Q.Adj a0 a3
        · have hnd' : [a0, a1, a2, a5, a4, a3].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true] at hLnd ⊢
            tauto
          have hch' : [a0, a1, a2, a5, a4, a3].IsChain Q.Adj := by
            simp [he01, he12, h2.1.symm, he45.symm, he34.symm]
          exact cycle_of_chain_list [a0, a1, a2, a5, a4, a3] (List.cons_ne_nil _ _) (by simp)
            hnd' hch' h2.2.symm
        · by_cases h3 : Q.Adj a5 a3 ∧ Q.Adj a0 a4
          · have hnd' : [a0, a1, a2, a3, a5, a4].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true] at hLnd ⊢
              tauto
            have hch' : [a0, a1, a2, a3, a5, a4].IsChain Q.Adj := by
              simp [he01, he12, he23, h3.1.symm, he45.symm]
            exact cycle_of_chain_list [a0, a1, a2, a3, a5, a4] (List.cons_ne_nil _ _) (by simp)
              hnd' hch' h3.2.symm
          · -- Contradiction: deg(a0) + deg(a5) >= 6, while at most 5 edges available!
            have ha0_cnt : 2 ≤ (if Q.Adj a0 a2 then 1 else 0) + (if Q.Adj a0 a3 then 1 else 0) +
                (if Q.Adj a0 a4 then 1 else 0) := by
              have hsub : Q.neighborFinset a0 ⊆ {a1} ∪
                  (({a2, a3, a4} : Finset W).filter (fun x => Q.Adj a0 x)) := by
                intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
                have hm := hhead_in hne x hx.symm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                · exact (Q.loopless.irrefl _ hx).elim
                · exact Or.inl rfl
                · exact Or.inr ⟨Or.inl rfl, hx⟩
                · exact Or.inr ⟨Or.inr (Or.inl rfl), hx⟩
                · exact Or.inr ⟨Or.inr (Or.inr rfl), hx⟩
                · exact (h50 hx.symm).elim
              have hc := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
              have hu := Finset.card_union_le ({a1} : Finset W)
                (({a2, a3, a4} : Finset W).filter (fun x => Q.Adj a0 x))
              have hnd234 : a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true] at hLnd
                tauto
              have hfc : (({a2, a3, a4} : Finset W).filter (fun x => Q.Adj a0 x)).card =
                  (if Q.Adj a0 a2 then 1 else 0) + (if Q.Adj a0 a3 then 1 else 0) +
                  (if Q.Adj a0 a4 then 1 else 0) := by
                rw [Finset.card_filter, Finset.sum_insert (by simp [hnd234.1, hnd234.2.1]),
                  Finset.sum_insert (by simp [hnd234.2.2]), Finset.sum_singleton]; omega
              have hd := hdeg a0; simp only [Finset.card_singleton] at hu; omega
            have ha5_cnt : 2 ≤ (if Q.Adj a5 a1 then 1 else 0) + (if Q.Adj a5 a2 then 1 else 0) +
                (if Q.Adj a5 a3 then 1 else 0) := by
              have hsub : Q.neighborFinset a5 ⊆ {a4} ∪
                  (({a1, a2, a3} : Finset W).filter (fun x => Q.Adj a5 x)) := by
                intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
                have hm := hlast_in hne x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                · exact (h50 hx).elim
                · exact Or.inr ⟨Or.inl rfl, hx⟩
                · exact Or.inr ⟨Or.inr (Or.inl rfl), hx⟩
                · exact Or.inr ⟨Or.inr (Or.inr rfl), hx⟩
                · exact Or.inl rfl
                · exact (Q.loopless.irrefl _ hx).elim
              have hc := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
              have hu := Finset.card_union_le ({a4} : Finset W)
                (({a1, a2, a3} : Finset W).filter (fun x => Q.Adj a5 x))
              have hnd123 : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true] at hLnd
                tauto
              have hfc : (({a1, a2, a3} : Finset W).filter (fun x => Q.Adj a5 x)).card =
                  (if Q.Adj a5 a1 then 1 else 0) + (if Q.Adj a5 a2 then 1 else 0) +
                  (if Q.Adj a5 a3 then 1 else 0) := by
                rw [Finset.card_filter, Finset.sum_insert (by simp [hnd123.1, hnd123.2.1]),
                  Finset.sum_insert (by simp [hnd123.2.2]), Finset.sum_singleton]; omega
              have hd := hdeg a5; simp only [Finset.card_singleton] at hu; omega
            split_ifs at ha0_cnt ha5_cnt
            all_goals
              first
              | omega
              | exact (h1 ⟨‹Q.Adj a5 a1›, ‹Q.Adj a0 a2›⟩).elim
              | exact (h2 ⟨‹Q.Adj a5 a2›, ‹Q.Adj a0 a3›⟩).elim
              | exact (h3 ⟨‹Q.Adj a5 a3›, ‹Q.Adj a0 a4›⟩).elim

open scoped Classical in
private lemma no_W6_deg5
    {V : Type} {G T U : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    {Q : SimpleGraph T.ConnectedComponent} [Fintype T.ConnectedComponent] [DecidableRel Q.Adj]
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 4)
    (hdeg3 : ∀ v : V, G.degree v = 3 →
      ∃ a b u : V, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧ G.degree u = 3)
    (hdeg4 : ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d))
    (_hU_deg3 : ∀ x y : V, U.Adj x y → G.degree x = 3 ∧ G.degree y = 3)
    (_hU_func : ∀ x y₁ y₂ : V, U.Adj x y₁ → U.Adj x y₂ → y₁ = y₂)
    (hnoU_in : ∀ u v : V, T.Reachable u v → ¬ U.Adj u v)
    (huniqU : ∀ u1 u2 v1 v2 : V,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2)
    (hQ_adj_iff : ∀ B₁ B₂ : T.ConnectedComponent,
      Q.Adj B₁ B₂ ↔ B₁ ≠ B₂ ∧ ∃ x y : V, x ∈ B₁.supp ∧ y ∈ B₂.supp ∧ U.Adj x y)
    (hQ_deg : ∀ B : T.ConnectedComponent,
      Q.degree B = (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card)
    (hB_info : ∀ B : T.ConnectedComponent,
      Fintype.card ↥B + 3 = 2 * Q.degree B ∧ 3 ≤ Q.degree B)
    (hcomp_detour : ∀ (B : T.ConnectedComponent) (u v : V), u ∈ B.supp → v ∈ B.supp → u ≠ v →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q.degree B - 2 ∧
        ∀ k : ℕ, k ≤ r →
          ∃ (M : List V) (hne : M ≠ []),
            M.length = r + 1 + k ∧ M.head hne = u ∧ M.getLast hne = v ∧
            M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ B.supp)
    (hports_ne : ∀ {B₁ B₂ : T.ConnectedComponent} {x₁ x₂ y₁ y₂ : V},
      B₁ ≠ B₂ → y₁ ∈ B₁.supp → y₂ ∈ B₂.supp → U.Adj x₁ y₁ → U.Adj x₂ y₂ → x₁ ≠ x₂)
    (hdisjW : ∀ {A C : T.ConnectedComponent}, A ≠ C → ∀ x, x ∈ A.supp → x ∉ C.supp)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hW6eq : Fintype.card T.ConnectedComponent = 6)
    (hE12 : 12 ≤ Q.edgeFinset.card)
    (B0 : T.ConnectedComponent) (hB0_5 : Q.degree B0 = 5) : False := by
  classical
  let W := T.ConnectedComponent
  have hdeg_le5 : ∀ B : W, Q.degree B ≤ 5 := fun B => by
    have := Q.degree_lt_card_verts B; omega
  have hhand := Q.sum_degrees_eq_twice_card_edges
  have hB0_card : Fintype.card ↥B0 = 7 := by have := (hB_info B0).1; omega
  have hB0_d3_cnt : (Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 3)).card = 5 := by
    rw [← hQ_deg B0, hB0_5]
  have hB0_d4_cnt : (Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 4)).card = 2 := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 3))
        (Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 4)) :=
      Finset.disjoint_filter.mpr (fun _ _ h3 h4 => by omega)
    have hun : Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 3) ∪
        Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 4) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hdeg x.val
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, hB0_card, hB0_d3_cnt] at hc; omega
  obtain ⟨sv1, sv2, hsv12, hD4eq⟩ := Finset.card_eq_two.mp hB0_d4_cnt
  let v1 : V := sv1.val
  let v2 : V := sv2.val
  have hv12 : v1 ≠ v2 := fun h => hsv12 (Subtype.ext h)
  have hv1_B0 : v1 ∈ B0.supp := sv1.property
  have hv2_B0 : v2 ∈ B0.supp := sv2.property
  have hsv1_m : sv1 ∈ Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 4) :=
    hD4eq.symm ▸ Finset.mem_insert_self sv1 {sv2}
  have hsv2_m : sv2 ∈ Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 4) :=
    hD4eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self sv2)
  have hv1_4 : G.degree v1 = 4 := (Finset.mem_filter.mp hsv1_m).2
  have hv2_4 : G.degree v2 = 4 := (Finset.mem_filter.mp hsv2_m).2
  have hB0_other_d3 : ∀ x : V, x ∈ B0.supp → x ≠ v1 → x ≠ v2 → G.degree x = 3 := by
    intro x hx hxn1 hxn2
    rcases hdeg x with h3 | h4
    · exact h3
    · exfalso
      have hm : (⟨x, hx⟩ : ↥B0) ∈ Finset.univ.filter (fun z : ↥B0 => G.degree z.val = 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
      rw [hD4eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact hxn1 (congrArg Subtype.val h)
      · exact hxn2 (congrArg Subtype.val h)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
    hv1a, hv1b, hv1c, hv1d, hab_e, hcd_e, hnac, hnad, hnbc, hnbd, hv1_nb⟩ := hdeg4 v1 hv1_4
  have hmemB0_of_T : ∀ x y : V, x ∈ B0.supp → T.Adj x y → y ∈ B0.supp := by
    intro x y hx hTxy
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (SimpleGraph.ConnectedComponent.eq.mpr hTxy.reachable.symm).trans hx
  have ha_B0 : a ∈ B0.supp := hmemB0_of_T v1 a hv1_B0 ((hTdef _ _).2 ⟨hv1a, b, hv1b, hab_e⟩)
  have hb_B0 : b ∈ B0.supp := hmemB0_of_T v1 b hv1_B0 ((hTdef _ _).2 ⟨hv1b, a, hv1a, hab_e.symm⟩)
  have hc_B0 : c ∈ B0.supp := hmemB0_of_T v1 c hv1_B0 ((hTdef _ _).2 ⟨hv1c, d, hv1d, hcd_e⟩)
  have hd_B0 : d ∈ B0.supp := hmemB0_of_T v1 d hv1_B0 ((hTdef _ _).2 ⟨hv1d, c, hv1c, hcd_e.symm⟩)
  -- Show v2 ∈ {a, b, c, d} (otherwise {v1, a, b, c, d} is closed under T.Adj, contradicting T.Reachable v1 v2!)
  have hv2_in : v2 = a ∨ v2 = b ∨ v2 = c ∨ v2 = d := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h2a, h2b, h2c, h2d⟩ := hnot
    have ha3 : G.degree a = 3 := hB0_other_d3 a ha_B0 hv1a.ne.symm h2a.symm
    have hb3 : G.degree b = 3 := hB0_other_d3 b hb_B0 hv1b.ne.symm h2b.symm
    have hc3 : G.degree c = 3 := hB0_other_d3 c hc_B0 hv1c.ne.symm h2c.symm
    have hd3' : G.degree d = 3 := hB0_other_d3 d hd_B0 hv1d.ne.symm h2d.symm
    have hTnb_d3 : ∀ x y z : V, G.degree x = 3 → G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ w : V, T.Adj x w → w = y ∨ w = z := by
      intro x y z hx3 hxy hxz hyz w hTxw
      have hTxy : T.Adj x y := (hTdef x y).2 ⟨hxy, z, hxz, hyz⟩
      have hTxz : T.Adj x z := (hTdef x z).2 ⟨hxz, y, hxy, hyz.symm⟩
      have hTcard : (T.neighborFinset x).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (deg3_T_U_structure hTdef hUdef hdeg3 hx3).1
      have hsub : ({y, z} : Finset V) ⊆ T.neighborFinset x := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with h | h
        · exact h ▸ (T.mem_neighborFinset x y).mpr hTxy
        · exact h ▸ (T.mem_neighborFinset x z).mpr hTxz
      have heq : ({y, z} : Finset V) = T.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyz.ne, hTcard])
      have hwm : w ∈ ({y, z} : Finset V) := heq.symm ▸ (T.mem_neighborFinset x w).mpr hTxw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; exact hwm
    let S5 : Finset V := {v1, a, b, c, d}
    have hclosed : ∀ x ∈ S5, ∀ y : V, T.Adj x y → y ∈ S5 := by
      intro x hx y hTxy
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with h | h | h | h | h
      · rcases hv1_nb y ((hTdef _ _).1 (h ▸ hTxy)).1 with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases hTnb_d3 a v1 b ha3 hv1a.symm hab_e hv1b y (h ▸ hTxy) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hTnb_d3 b v1 a hb3 hv1b.symm hab_e.symm hv1a y (h ▸ hTxy) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hTnb_d3 c v1 d hc3 hv1c.symm hcd_e hv1d y (h ▸ hTxy) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases hTnb_d3 d v1 c hd3' hv1d.symm hcd_e.symm hv1c y (h ▸ hTxy) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hreach : T.Reachable v1 v2 := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 v1).1 hv1_B0).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 v2).1 hv2_B0).symm
    obtain ⟨p⟩ := hreach
    have hp_in : ∀ (u w : V) (q : T.Walk u w), u ∈ S5 → w ∈ S5 := by
      intro u w q
      induction q with
      | nil => exact id
      | cons hTq _ ih => intro hu; exact ih (hclosed _ hu _ hTq)
    have hv2_inS : v2 ∈ S5 := hp_in v1 v2 p (by simp [S5])
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hv2_inS
    rcases hv2_inS with h | h | h | h | h
    · exact hv12 h.symm
    · exact h2a h
    · exact h2b h
    · exact h2c h
    · exact h2d h
  -- Normalize v1's wings into {p1, p2} (leaf wing of v1) and {v2, dm} (middle wing with v2)
  have hv1_wings : ∃ p1 p2 dm : V,
      p1 ∈ B0.supp ∧ p2 ∈ B0.supp ∧ dm ∈ B0.supp ∧
      p1 ≠ p2 ∧ p1 ≠ dm ∧ p2 ≠ dm ∧ p1 ≠ v1 ∧ p2 ≠ v1 ∧ dm ≠ v1 ∧
      p1 ≠ v2 ∧ p2 ≠ v2 ∧ dm ≠ v2 ∧
      G.Adj v1 p1 ∧ G.Adj v1 p2 ∧ G.Adj p1 p2 ∧
      G.Adj v1 v2 ∧ G.Adj v1 dm ∧ G.Adj v2 dm ∧
      ¬ G.Adj v2 p1 ∧ ¬ G.Adj v2 p2 := by
    rcases hv2_in with h | h | h | h
    · subst h
      exact ⟨c, d, b, hc_B0, hd_B0, hb_B0, hcd, hbc.symm, hbd.symm, hv1c.ne.symm, hv1d.ne.symm, hv1b.ne.symm,
        hac.symm, had.symm, hab.symm, hv1c, hv1d, hcd_e, hv1a, hv1b, hab_e, hnac, hnad⟩
    · subst h
      exact ⟨c, d, a, hc_B0, hd_B0, ha_B0, hcd, hac.symm, had.symm, hv1c.ne.symm, hv1d.ne.symm, hv1a.ne.symm,
        hbc.symm, hbd.symm, hab, hv1c, hv1d, hcd_e, hv1b, hv1a, hab_e.symm, hnbc, hnbd⟩
    · subst h
      exact ⟨a, b, d, ha_B0, hb_B0, hd_B0, hab, had, hbd, hv1a.ne.symm, hv1b.ne.symm, hv1d.ne.symm,
        hac, hbc, hcd.symm, hv1a, hv1b, hab_e, hv1c, hv1d, hcd_e, fun h' => hnac h'.symm, fun h' => hnbc h'.symm⟩
    · subst h
      exact ⟨a, b, c, ha_B0, hb_B0, hc_B0, hab, hac, hbc, hv1a.ne.symm, hv1b.ne.symm, hv1c.ne.symm,
        had, hbd, hcd, hv1a, hv1b, hab_e, hv1d, hv1c, hcd_e.symm, fun h' => hnad h'.symm, fun h' => hnbd h'.symm⟩
  obtain ⟨p1, p2, dm, hp1_B0, hp2_B0, hdm_B0, hp12, hp1d, hp2d, hp1v1, hp2v1, hdmv1,
    hp1v2, hp2v2, hdmv2, hv1p1, hv1p2, hp1p2, hv1v2, hv1dm, hv2dm, hnv2p1, hnv2p2⟩ := hv1_wings
  -- Now extract v2's other wing {p3, p4} via hdeg4 v2!
  obtain ⟨q1, q2, q3, q4, hq12, hq13, hq14, hq23, hq24, hq34,
    hv2q1, hv2q2, hv2q3, hv2q4, hq12_e, hq34_e, hnq13, hnq14, hnq23, hnq24, hv2_nb⟩ := hdeg4 v2 hv2_4
  have hv2_other_wing : ∃ p3 p4 : V,
      p3 ∈ B0.supp ∧ p4 ∈ B0.supp ∧
      p3 ≠ p4 ∧ p3 ≠ v1 ∧ p4 ≠ v1 ∧ p3 ≠ v2 ∧ p4 ≠ v2 ∧ p3 ≠ dm ∧ p4 ≠ dm ∧
      p3 ≠ p1 ∧ p3 ≠ p2 ∧ p4 ≠ p1 ∧ p4 ≠ p2 ∧
      G.Adj v2 p3 ∧ G.Adj v2 p4 ∧ G.Adj p3 p4 := by
    have hv1_q := hv2_nb v1 hv1v2.symm
    have hdm_q := hv2_nb dm hv2dm
    have hq3_B0 : q3 ∈ B0.supp := hmemB0_of_T v2 q3 hv2_B0 ((hTdef _ _).2 ⟨hv2q3, q4, hv2q4, hq34_e⟩)
    have hq4_B0 : q4 ∈ B0.supp := hmemB0_of_T v2 q4 hv2_B0 ((hTdef _ _).2 ⟨hv2q4, q3, hv2q3, hq34_e.symm⟩)
    have hq1_B0 : q1 ∈ B0.supp := hmemB0_of_T v2 q1 hv2_B0 ((hTdef _ _).2 ⟨hv2q1, q2, hv2q2, hq12_e⟩)
    have hq2_B0 : q2 ∈ B0.supp := hmemB0_of_T v2 q2 hv2_B0 ((hTdef _ _).2 ⟨hv2q2, q1, hv2q1, hq12_e.symm⟩)
    rcases hv1_q with h1 | h1 | h1 | h1
    · rcases hdm_q with h2 | h2 | h2 | h2
      · exact (hdmv1 (h2.trans h1.symm)).elim
      · exact ⟨q3, q4, hq3_B0, hq4_B0, hq34, h1 ▸ hq13.symm, h1 ▸ hq14.symm, hv2q3.ne.symm, hv2q4.ne.symm,
          h2 ▸ hq23.symm, h2 ▸ hq24.symm, fun h => hnv2p1 (h ▸ hv2q3), fun h => hnv2p2 (h ▸ hv2q3),
          fun h => hnv2p1 (h ▸ hv2q4), fun h => hnv2p2 (h ▸ hv2q4), hv2q3, hv2q4, hq34_e⟩
      · exact (hnq13 (h1 ▸ h2 ▸ hv1dm)).elim
      · exact (hnq14 (h1 ▸ h2 ▸ hv1dm)).elim
    · rcases hdm_q with h2 | h2 | h2 | h2
      · exact ⟨q3, q4, hq3_B0, hq4_B0, hq34, h1 ▸ hq23.symm, h1 ▸ hq24.symm, hv2q3.ne.symm, hv2q4.ne.symm,
          h2 ▸ hq13.symm, h2 ▸ hq14.symm, fun h => hnv2p1 (h ▸ hv2q3), fun h => hnv2p2 (h ▸ hv2q3),
          fun h => hnv2p1 (h ▸ hv2q4), fun h => hnv2p2 (h ▸ hv2q4), hv2q3, hv2q4, hq34_e⟩
      · exact (hdmv1 (h2.trans h1.symm)).elim
      · exact (hnq23 (h1 ▸ h2 ▸ hv1dm)).elim
      · exact (hnq24 (h1 ▸ h2 ▸ hv1dm)).elim
    · rcases hdm_q with h2 | h2 | h2 | h2
      · exact (hnq13 (h1 ▸ h2 ▸ hv1dm.symm)).elim
      · exact (hnq23 (h1 ▸ h2 ▸ hv1dm.symm)).elim
      · exact (hdmv1 (h2.trans h1.symm)).elim
      · exact ⟨q1, q2, hq1_B0, hq2_B0, hq12, h1 ▸ hq13, h1 ▸ hq23, hv2q1.ne.symm, hv2q2.ne.symm,
          h2 ▸ hq14, h2 ▸ hq24, fun h => hnv2p1 (h ▸ hv2q1), fun h => hnv2p2 (h ▸ hv2q1),
          fun h => hnv2p1 (h ▸ hv2q2), fun h => hnv2p2 (h ▸ hv2q2), hv2q1, hv2q2, hq12_e⟩
    · rcases hdm_q with h2 | h2 | h2 | h2
      · exact (hnq14 (h1 ▸ h2 ▸ hv1dm.symm)).elim
      · exact (hnq24 (h1 ▸ h2 ▸ hv1dm.symm)).elim
      · exact ⟨q1, q2, hq1_B0, hq2_B0, hq12, h1 ▸ hq14, h1 ▸ hq24, hv2q1.ne.symm, hv2q2.ne.symm,
          h2 ▸ hq13, h2 ▸ hq23, fun h => hnv2p1 (h ▸ hv2q1), fun h => hnv2p2 (h ▸ hv2q1),
          fun h => hnv2p1 (h ▸ hv2q2), fun h => hnv2p2 (h ▸ hv2q2), hv2q1, hv2q2, hq12_e⟩
      · exact (hdmv1 (h2.trans h1.symm)).elim
  obtain ⟨p3, p4, hp3_B0, hp4_B0, hp34, hp3v1, hp4v1, hp3v2, hp4v2, hp3d, hp4d,
    hp31, hp32, hp41, hp42, hv2p3, hv2p4, hp3p4⟩ := hv2_other_wing
  -- All 5 ports p1, p2, p3, p4, dm have degree 3!
  have hp1_3 : G.degree p1 = 3 := hB0_other_d3 p1 hp1_B0 hp1v1 hp1v2
  have hp2_3 : G.degree p2 = 3 := hB0_other_d3 p2 hp2_B0 hp2v1 hp2v2
  have hp3_3 : G.degree p3 = 3 := hB0_other_d3 p3 hp3_B0 hp3v1 hp3v2
  have hp4_3 : G.degree p4 = 3 := hB0_other_d3 p4 hp4_B0 hp4v1 hp4v2
  have hdm_3 : G.degree dm = 3 := hB0_other_d3 dm hdm_B0 hdmv1 hdmv2
  -- Explicit cross-leaf detours inside B0 of lengths 4, 5, 6, 7 (i.e. 4 + k for k ≤ 3)
  have hB0_cross : ∀ (x x' y y' : V),
      ((x = p1 ∧ x' = p2) ∨ (x = p2 ∧ x' = p1)) →
      ((y = p3 ∧ y' = p4) ∨ (y = p4 ∧ y' = p3)) →
      ∀ k : ℕ, k ≤ 3 → ∃ (M0 : List V) (hne0 : M0 ≠ []),
        M0.length = 4 + k ∧ M0.head hne0 = y ∧ M0.getLast hne0 = x ∧
        M0.Nodup ∧ M0.IsChain G.Adj ∧ ∀ z ∈ M0, z ∈ B0.supp := by
    intro x x' y y' hxx hyy k hk
    have hxy_all :
        x ∈ B0.supp ∧ x' ∈ B0.supp ∧ y ∈ B0.supp ∧ y' ∈ B0.supp ∧
        x ≠ x' ∧ y ≠ y' ∧ x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' ∧
        x ≠ v1 ∧ x' ≠ v1 ∧ y ≠ v1 ∧ y' ≠ v1 ∧
        x ≠ v2 ∧ x' ≠ v2 ∧ y ≠ v2 ∧ y' ≠ v2 ∧
        x ≠ dm ∧ x' ≠ dm ∧ y ≠ dm ∧ y' ≠ dm ∧
        G.Adj v1 x ∧ G.Adj v1 x' ∧ G.Adj x' x ∧
        G.Adj v2 y ∧ G.Adj v2 y' ∧ G.Adj y y' := by
      rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp1_B0, hp2_B0, hp3_B0, hp4_B0, hp12, hp34, hp31.symm, hp41.symm, hp32.symm, hp42.symm,
          hp1v1, hp2v1, hp3v1, hp4v1, hp1v2, hp2v2, hp3v2, hp4v2, hp1d, hp2d, hp3d, hp4d,
          hv1p1, hv1p2, hp1p2.symm, hv2p3, hv2p4, hp3p4⟩
      · exact ⟨hp1_B0, hp2_B0, hp4_B0, hp3_B0, hp12, hp34.symm, hp41.symm, hp31.symm, hp42.symm, hp32.symm,
          hp1v1, hp2v1, hp4v1, hp3v1, hp1v2, hp2v2, hp4v2, hp3v2, hp1d, hp2d, hp4d, hp3d,
          hv1p1, hv1p2, hp1p2.symm, hv2p4, hv2p3, hp3p4.symm⟩
      · exact ⟨hp2_B0, hp1_B0, hp3_B0, hp4_B0, hp12.symm, hp34, hp32.symm, hp42.symm, hp31.symm, hp41.symm,
          hp2v1, hp1v1, hp3v1, hp4v1, hp2v2, hp1v2, hp3v2, hp4v2, hp2d, hp1d, hp3d, hp4d,
          hv1p2, hv1p1, hp1p2, hv2p3, hv2p4, hp3p4⟩
      · exact ⟨hp2_B0, hp1_B0, hp4_B0, hp3_B0, hp12.symm, hp34.symm, hp42.symm, hp32.symm, hp41.symm, hp31.symm,
          hp2v1, hp1v1, hp4v1, hp3v1, hp2v2, hp1v2, hp4v2, hp3v2, hp2d, hp1d, hp4d, hp3d,
          hv1p2, hv1p1, hp1p2, hv2p4, hv2p3, hp3p4.symm⟩
    obtain ⟨hxB, hx'B, hyB, hy'B, hxx', hyy', hxy, hxy', hx'y, hx'y',
      hxv1, hx'v1, hyv1, hy'v1, hxv2, hx'v2, hyv2, hy'v2, hxd, hx'd, hyd, hy'd,
      hv1x, hv1x', hx'x, hv2y, hv2y', hyy'_e⟩ := hxy_all
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · refine ⟨[y, v2, v1, x], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyv2, hyv1, hxy.symm⟩, ⟨hv12.symm, hxv2.symm⟩, hxv1.symm⟩
      · simp [hv2y.symm, hv1v2.symm, hv1x]
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · refine ⟨[y, v2, v1, x', x], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyv2, hyv1, hx'y.symm, hxy.symm⟩, ⟨hv12.symm, hx'v2.symm, hxv2.symm⟩,
          ⟨hx'v1.symm, hxv1.symm⟩, hxx'.symm⟩
      · simp [hv2y.symm, hv1v2.symm, hv1x', hx'x]
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · refine ⟨[y, v2, dm, v1, x', x], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyv2, hyd, hyv1, hx'y.symm, hxy.symm⟩, ⟨hdmv2.symm, hv12.symm, hx'v2.symm, hxv2.symm⟩,
          ⟨hdmv1, hx'd.symm, hxd.symm⟩, ⟨hx'v1.symm, hxv1.symm⟩, hxx'.symm⟩
      · simp [hv2y.symm, hv2dm, hv1dm.symm, hv1x', hx'x]
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · refine ⟨[y, y', v2, dm, v1, x', x], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyy', hyv2, hyd, hyv1, hx'y.symm, hxy.symm⟩,
          ⟨hy'v2, hy'd, hy'v1, hx'y'.symm, hxy'.symm⟩,
          ⟨hdmv2.symm, hv12.symm, hx'v2.symm, hxv2.symm⟩,
          ⟨hdmv1, hx'd.symm, hxd.symm⟩, ⟨hx'v1.symm, hxv1.symm⟩, hxx'.symm⟩
      · simp [hyy'_e, hv2y'.symm, hv2dm, hv1dm.symm, hv1x', hx'x]
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- Build the 5 neighbor components A1, A2, A3, A4, A5 of B0!
  obtain ⟨_, u1, hU1, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp1_3
  obtain ⟨_, u2, hU2, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp2_3
  obtain ⟨_, u3, hU3, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp3_3
  obtain ⟨_, u4, hU4, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp4_3
  obtain ⟨_, u5, hU5, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hdm_3
  let A1 : W := T.connectedComponentMk u1
  let A2 : W := T.connectedComponentMk u2
  let A3 : W := T.connectedComponentMk u3
  let A4 : W := T.connectedComponentMk u4
  let A5 : W := T.connectedComponentMk u5
  have hA_info : ∀ (p u : V), p ∈ B0.supp → U.Adj p u →
      B0 ≠ T.connectedComponentMk u ∧ Q.Adj B0 (T.connectedComponentMk u) := by
    intro p u hpB hUpu
    have hne : B0 ≠ T.connectedComponentMk u := by
      intro h
      have : T.Reachable p u := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p).1 hpB).trans h
      exact hnoU_in p u this hUpu
    exact ⟨hne, (hQ_adj_iff _ _).2 ⟨hne, p, u, hpB, (SimpleGraph.ConnectedComponent.mem_supp_iff _ u).2 rfl, hUpu⟩⟩
  have hA_ne : ∀ (p q u v : V), p ∈ B0.supp → q ∈ B0.supp → p ≠ q →
      U.Adj p u → U.Adj q v → T.connectedComponentMk u ≠ T.connectedComponentMk v := by
    intro p q u v hpB hqB hpq hUpu hUqv heq
    have hdisj : ¬ T.Reachable p u := fun hr => hnoU_in p u hr hUpu
    have hpq_r : T.Reachable p q := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p).1 hpB).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 q).1 hqB).symm
    have huv_r : T.Reachable u v := SimpleGraph.ConnectedComponent.eq.mp heq
    exact hpq (huniqU p q u v hdisj hpq_r huv_r hUpu hUqv).1
  have hB0A1 : B0 ≠ A1 := (hA_info p1 u1 hp1_B0 hU1).1
  have hB0A2 : B0 ≠ A2 := (hA_info p2 u2 hp2_B0 hU2).1
  have hB0A3 : B0 ≠ A3 := (hA_info p3 u3 hp3_B0 hU3).1
  have hB0A4 : B0 ≠ A4 := (hA_info p4 u4 hp4_B0 hU4).1
  have hB0A5 : B0 ≠ A5 := (hA_info dm u5 hdm_B0 hU5).1
  have hQ01 := (hA_info p1 u1 hp1_B0 hU1).2
  have hQ02 := (hA_info p2 u2 hp2_B0 hU2).2
  have hQ03 := (hA_info p3 u3 hp3_B0 hU3).2
  have hQ04 := (hA_info p4 u4 hp4_B0 hU4).2
  have hQ05 := (hA_info dm u5 hdm_B0 hU5).2
  have hA12 : A1 ≠ A2 := hA_ne p1 p2 u1 u2 hp1_B0 hp2_B0 hp12 hU1 hU2
  have hA13 : A1 ≠ A3 := hA_ne p1 p3 u1 u3 hp1_B0 hp3_B0 hp31.symm hU1 hU3
  have hA14 : A1 ≠ A4 := hA_ne p1 p4 u1 u4 hp1_B0 hp4_B0 hp41.symm hU1 hU4
  have hA15 : A1 ≠ A5 := hA_ne p1 dm u1 u5 hp1_B0 hdm_B0 hp1d hU1 hU5
  have hA23 : A2 ≠ A3 := hA_ne p2 p3 u2 u3 hp2_B0 hp3_B0 hp32.symm hU2 hU3
  have hA24 : A2 ≠ A4 := hA_ne p2 p4 u2 u4 hp2_B0 hp4_B0 hp42.symm hU2 hU4
  have hA25 : A2 ≠ A5 := hA_ne p2 dm u2 u5 hp2_B0 hdm_B0 hp2d hU2 hU5
  have hA34 : A3 ≠ A4 := hA_ne p3 p4 u3 u4 hp3_B0 hp4_B0 hp34 hU3 hU4
  have hA35 : A3 ≠ A5 := hA_ne p3 dm u3 u5 hp3_B0 hdm_B0 hp3d hU3 hU5
  have hA45 : A4 ≠ A5 := hA_ne p4 dm u4 u5 hp4_B0 hdm_B0 hp4d hU4 hU5
  have hW_eq6 : (Finset.univ : Finset W) = {B0, A1, A2, A3, A4, A5} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hW6eq,
      Finset.card_insert_of_notMem (by simp [hB0A1, hB0A2, hB0A3, hB0A4, hB0A5]),
      Finset.card_insert_of_notMem (by simp [hA12, hA13, hA14, hA15]),
      Finset.card_insert_of_notMem (by simp [hA23, hA24, hA25]),
      Finset.card_insert_of_notMem (by simp [hA34, hA35]),
      Finset.card_pair hA45]
  -- Key claim: no Z ≠ B0 is adjacent to both an element of {A1, A2} and an element of {A3, A4}!
  have hno_cross_cn : ∀ (x x' y y' ui uj : V),
      ((x = p1 ∧ x' = p2 ∧ ui = u1) ∨ (x = p2 ∧ x' = p1 ∧ ui = u2)) →
      ((y = p3 ∧ y' = p4 ∧ uj = u3) ∨ (y = p4 ∧ y' = p3 ∧ uj = u4)) →
      ∀ Z : W, Z ≠ B0 →
        ¬ (Q.Adj (T.connectedComponentMk ui) Z ∧ Q.Adj (T.connectedComponentMk uj) Z) := by
    intro x x' y y' ui uj hxi hyj Z hZB0 ⟨hQiZ, hQjZ⟩
    let Ai : W := T.connectedComponentMk ui
    let Aj : W := T.connectedComponentMk uj
    have hdata : x ∈ B0.supp ∧ y ∈ B0.supp ∧ U.Adj x ui ∧ U.Adj y uj ∧
        B0 ≠ Ai ∧ B0 ≠ Aj ∧ Ai ≠ Aj ∧
        ((x = p1 ∧ x' = p2) ∨ (x = p2 ∧ x' = p1)) ∧
        ((y = p3 ∧ y' = p4) ∨ (y = p4 ∧ y' = p3)) := by
      rcases hxi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hyj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hp1_B0, hp3_B0, hU1, hU3, hB0A1, hB0A3, hA13, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hp1_B0, hp4_B0, hU1, hU4, hB0A1, hB0A4, hA14, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨hp2_B0, hp3_B0, hU2, hU3, hB0A2, hB0A3, hA23, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hp2_B0, hp4_B0, hU2, hU4, hB0A2, hB0A4, hA24, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨hxB0, hyB0, hUi, hUj, hB0i, hB0j, hij, hxx', hyy'⟩ := hdata
    have hui_Ai : ui ∈ Ai.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff Ai ui).2 rfl
    have huj_Aj : uj ∈ Aj.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff Aj uj).2 rfl
    obtain ⟨hAiZ, xi, z1, hxi_Ai, hz1_Z, hU_iZ⟩ := (hQ_adj_iff _ _).1 hQiZ
    obtain ⟨hAjZ, xj, z2, hxj_Aj, hz2_Z, hU_jZ⟩ := (hQ_adj_iff _ _).1 hQjZ
    have hne_i : ui ≠ xi := hports_ne hZB0.symm hxB0 hz1_Z hUi.symm hU_iZ
    have hne_Z : z1 ≠ z2 := hports_ne hij hxi_Ai hxj_Aj hU_iZ.symm hU_jZ.symm
    have hne_j : xj ≠ uj := hports_ne hZB0 hz2_Z hyB0 hU_jZ hUj.symm
    obtain ⟨r1, hr1_pos, hr1_le, hexp1⟩ := hcomp_detour Ai ui xi hui_Ai hxi_Ai hne_i
    obtain ⟨r2, hr2_pos, hr2_le, hexp2⟩ := hcomp_detour Z z1 z2 hz1_Z hz2_Z hne_Z
    obtain ⟨r3, hr3_pos, hr3_le, hexp3⟩ := hcomp_detour Aj xj uj hxj_Aj huj_Aj hne_j
    have hr1_3 : r1 ≤ 3 := by have := hdeg_le5 Ai; omega
    have hr2_3 : r2 ≤ 3 := by have := hdeg_le5 Z; omega
    have hr3_3 : r3 ≤ 3 := by have := hdeg_le5 Aj; omega
    let Rtot := 3 + r1 + r2 + r3
    let delta := 12 - Rtot
    let k0 := min delta 3
    let k1 := min (delta - k0) r1
    let k2 := min (delta - k0 - k1) r2
    let k3 := delta - k0 - k1 - k2
    have hk0 : k0 ≤ 3 := Nat.min_le_right _ _
    have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
    have hk2 : k2 ≤ r2 := Nat.min_le_right _ _
    have hk3 : k3 ≤ r3 := by omega
    have hksum : k0 + k1 + k2 + k3 = delta := by omega
    obtain ⟨M0, hne0, hlen0, hh0, hl0, hnd0, hch0, hB0m⟩ := hB0_cross x x' y y' hxx' hyy' k0 hk0
    obtain ⟨M1, hne1, hlen1, hh1, hl1, hnd1, hch1, hAim⟩ := hexp1 k1 hk1
    obtain ⟨M2, hne2, hlen2, hh2, hl2, hnd2, hch2, hZm⟩ := hexp2 k2 hk2
    obtain ⟨M3, hne3, hlen3, hh3, hl3, hnd3, hch3, hAjm⟩ := hexp3 k3 hk3
    let M01 := M0 ++ M1
    let M012 := M01 ++ M2
    let M := M012 ++ M3
    have hne01 : M01 ≠ [] := List.append_ne_nil_of_left_ne_nil hne0 _
    have hne012 : M012 ≠ [] := List.append_ne_nil_of_left_ne_nil hne01 _
    have hneM : M ≠ [] := List.append_ne_nil_of_left_ne_nil hne012 _
    have hlenM : M.length = 16 := by
      simp only [M, M012, M01, List.length_append, hlen0, hlen1, hlen2, hlen3]; omega
    have hnd01 : M01.Nodup := List.nodup_append.mpr
      ⟨hnd0, hnd1, fun a ha b hb hab => hdisjW hB0i a (hB0m a ha) (hab ▸ hAim b hb)⟩
    have hnd012 : M012.Nodup := List.nodup_append.mpr ⟨hnd01, hnd2, fun a ha b hb hab => by
      rcases List.mem_append.mp ha with ha0 | ha1
      · exact hdisjW hZB0.symm a (hB0m a ha0) (hab ▸ hZm b hb)
      · exact hdisjW hAiZ a (hAim a ha1) (hab ▸ hZm b hb)⟩
    have hndM : M.Nodup := List.nodup_append.mpr ⟨hnd012, hnd3, fun a ha b hb hab => by
      rcases List.mem_append.mp ha with ha01 | ha2
      · rcases List.mem_append.mp ha01 with ha0 | ha1
        · exact hdisjW hB0j a (hB0m a ha0) (hab ▸ hAjm b hb)
        · exact hdisjW hij a (hAim a ha1) (hab ▸ hAjm b hb)
      · exact hdisjW hAjZ.symm a (hZm a ha2) (hab ▸ hAjm b hb)⟩
    have hch01 : M01.IsChain G.Adj := append_chain_list hne0 hne1 hch0 hch1 (by rw [hl0, hh1]; exact ((hUdef _ _).1 hUi).1)
    have hch012 : M012.IsChain G.Adj := append_chain_list hne01 hne2 hch01 hch2
      (by rw [List.getLast_append_of_ne_nil _ hne1, hl1, hh2]; exact ((hUdef _ _).1 hU_iZ).1)
    have hchM : M.IsChain G.Adj := append_chain_list hne012 hne3 hch012 hch3
      (by rw [List.getLast_append_of_ne_nil _ hne2, hl2, hh3]; exact ((hUdef _ _).1 hU_jZ).1.symm)
    have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
      rw [List.getLast_append_of_ne_nil _ hne3, List.head_append_of_ne_nil hne012,
        List.head_append_of_ne_nil hne01, List.head_append_of_ne_nil hne0, hl3, hh0]
      exact ((hUdef _ _).1 hUj).1.symm
    obtain ⟨w0, c0, hc0, hclen0⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
    exact hnopow ⟨4, w0, c0, by omega, hc0, by norm_num; omega⟩
  -- Convenient specialization of hno_cross_cn to A1, A2, A3, A4!
  have hnc13 : ∀ Z : W, Z ≠ B0 → ¬ (Q.Adj A1 Z ∧ Q.Adj A3 Z) :=
    hno_cross_cn p1 p2 p3 p4 u1 u3 (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩)
  have hnc14 : ∀ Z : W, Z ≠ B0 → ¬ (Q.Adj A1 Z ∧ Q.Adj A4 Z) :=
    hno_cross_cn p1 p2 p4 p3 u1 u4 (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
  have hnc23 : ∀ Z : W, Z ≠ B0 → ¬ (Q.Adj A2 Z ∧ Q.Adj A3 Z) :=
    hno_cross_cn p2 p1 p3 p4 u2 u3 (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩)
  have hnc24 : ∀ Z : W, Z ≠ B0 → ¬ (Q.Adj A2 Z ∧ Q.Adj A4 Z) :=
    hno_cross_cn p2 p1 p4 p3 u2 u4 (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
  -- Symmetric degree-sum contradiction helper when A5 misses {X3, X4}!
  have hdeg_contra : ∀ (X1 X2 X3 X4 : W),
      (Finset.univ : Finset W) = {B0, X1, X2, X3, X4, A5} →
      X1 ≠ X2 → X3 ≠ X4 →
      B0 ≠ X1 → B0 ≠ X2 → B0 ≠ X3 → B0 ≠ X4 →
      X1 ≠ X3 → X1 ≠ X4 → X2 ≠ X3 → X2 ≠ X4 →
      X1 ≠ A5 → X2 ≠ A5 → X3 ≠ A5 → X4 ≠ A5 →
      (∀ Z : W, Z ≠ B0 → ¬ (Q.Adj X1 Z ∧ Q.Adj X3 Z)) →
      (∀ Z : W, Z ≠ B0 → ¬ (Q.Adj X1 Z ∧ Q.Adj X4 Z)) →
      (∀ Z : W, Z ≠ B0 → ¬ (Q.Adj X2 Z ∧ Q.Adj X3 Z)) →
      (∀ Z : W, Z ≠ B0 → ¬ (Q.Adj X2 Z ∧ Q.Adj X4 Z)) →
      ¬ Q.Adj A5 X3 → ¬ Q.Adj A5 X4 → False := by
    intro X1 X2 X3 X4 huniv hX12 hX34 h01 h02 h03 h04 h13 h14 h23 h24 h15 h25 h35 h45
      hn13 hn14 hn23 hn24 hna53 hna54
    -- X3 has deg >= 3, X3 ≁ A5, so X3 has a neighbor in {X1, X2} (else N(X3) ⊆ {B0, X4}, card ≤ 2)!
    have hX3_12 : Q.Adj X3 X1 ∨ Q.Adj X3 X2 := by
      by_contra hno
      push Not at hno
      have hsub : Q.neighborFinset X3 ⊆ {B0, X4} := by
        intro z hz; have h3z := (Q.mem_neighborFinset X3 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hno.1 h3z).elim
        · exact (hno.2 h3z).elim
        · exact (Q.loopless.irrefl _ h3z).elim
        · exact Or.inr rfl
        · exact (hna53 h3z.symm).elim
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have := (hB_info X3).2; have := Finset.card_le_two (a := B0) (b := X4); omega
    have hna34 : ¬ Q.Adj X3 X4 := fun h34 =>
      hX3_12.elim (fun h31 => hn14 X3 h03.symm ⟨h31.symm, h34.symm⟩)
        (fun h32 => hn24 X3 h03.symm ⟨h32.symm, h34.symm⟩)
    have hna12 : ¬ Q.Adj X1 X2 := fun h12 =>
      hX3_12.elim (fun h31 => hn23 X1 h01.symm ⟨h12.symm, h31⟩)
        (fun h32 => hn13 X2 h02.symm ⟨h12, h32⟩)
    have hdeg_le : ∀ (v : W) (S : Finset W), Q.neighborFinset v ⊆ S → Q.degree v ≤ S.card := fun v S h => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card h
    have hdX1 : Q.degree X1 ≤ 4 := by
      have hsub : Q.neighborFinset X1 ⊆ {B0, X3, X4, A5} := by
        intro z hz; have h1z := (Q.mem_neighborFinset X1 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (Q.loopless.irrefl _ h1z).elim
        · exact (hna12 h1z).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have h1 := hdeg_le X1 _ hsub
      have h2 := Finset.card_insert_le B0 ({X3, X4, A5} : Finset W)
      have h3 := Finset.card_insert_le X3 ({X4, A5} : Finset W)
      have h4 := Finset.card_le_two (a := X4) (b := A5)
      omega
    have hdX2 : Q.degree X2 ≤ 4 := by
      have hsub : Q.neighborFinset X2 ⊆ {B0, X3, X4, A5} := by
        intro z hz; have h2z := (Q.mem_neighborFinset X2 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hna12 h2z.symm).elim
        · exact (Q.loopless.irrefl _ h2z).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have h1 := hdeg_le X2 _ hsub
      have h2 := Finset.card_insert_le B0 ({X3, X4, A5} : Finset W)
      have h3 := Finset.card_insert_le X3 ({X4, A5} : Finset W)
      have h4 := Finset.card_le_two (a := X4) (b := A5)
      omega
    have hdX3 : Q.degree X3 ≤ 3 := by
      have hsub : Q.neighborFinset X3 ⊆ {B0, X1, X2} := by
        intro z hz; have h3z := (Q.mem_neighborFinset X3 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (Q.loopless.irrefl _ h3z).elim
        · exact (hna34 h3z).elim
        · exact (hna53 h3z.symm).elim
      have h1 := hdeg_le X3 _ hsub
      have h2 := Finset.card_insert_le B0 ({X1, X2} : Finset W)
      have h3 := Finset.card_le_two (a := X1) (b := X2); omega
    have hdX4 : Q.degree X4 ≤ 3 := by
      have hsub : Q.neighborFinset X4 ⊆ {B0, X1, X2} := by
        intro z hz; have h4z := (Q.mem_neighborFinset X4 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hna34 h4z.symm).elim
        · exact (Q.loopless.irrefl _ h4z).elim
        · exact (hna54 h4z.symm).elim
      have h1 := hdeg_le X4 _ hsub
      have h2 := Finset.card_insert_le B0 ({X1, X2} : Finset W)
      have h3 := Finset.card_le_two (a := X1) (b := X2); omega
    have hdA5 : Q.degree A5 ≤ 3 := by
      have hsub : Q.neighborFinset A5 ⊆ {B0, X1, X2} := by
        intro z hz; have h5z := (Q.mem_neighborFinset A5 z).mp hz
        have hzm : z ∈ ({B0, X1, X2, X3, X4, A5} : Finset W) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hna53 h5z).elim
        · exact (hna54 h5z).elim
        · exact (Q.loopless.irrefl _ h5z).elim
      have h1 := hdeg_le A5 _ hsub
      have h2 := Finset.card_insert_le B0 ({X1, X2} : Finset W)
      have h3 := Finset.card_le_two (a := X1) (b := X2); omega
    have hsum_all : ∑ B : W, Q.degree B =
        Q.degree B0 + Q.degree X1 + Q.degree X2 + Q.degree X3 + Q.degree X4 + Q.degree A5 := by
      rw [huniv,
        Finset.sum_insert (by simp [h01, h02, h03, h04, hB0A5]),
        Finset.sum_insert (by simp [hX12, h13, h14, h15]),
        Finset.sum_insert (by simp [h23, h24, h25]),
        Finset.sum_insert (by simp [hX34, h35]),
        Finset.sum_pair h45]
      omega
    have hhandW : ∑ B : W, Q.degree B = 2 * Q.edgeFinset.card := hhand
    omega
  by_cases h512 : Q.Adj A5 A1 ∨ Q.Adj A5 A2
  · have hna53 : ¬ Q.Adj A5 A3 := fun h53 =>
      h512.elim (fun h51 => hnc13 A5 hB0A5.symm ⟨h51.symm, h53.symm⟩)
        (fun h52 => hnc23 A5 hB0A5.symm ⟨h52.symm, h53.symm⟩)
    have hna54 : ¬ Q.Adj A5 A4 := fun h54 =>
      h512.elim (fun h51 => hnc14 A5 hB0A5.symm ⟨h51.symm, h54.symm⟩)
        (fun h52 => hnc24 A5 hB0A5.symm ⟨h52.symm, h54.symm⟩)
    exact hdeg_contra A1 A2 A3 A4 hW_eq6 hA12 hA34 hB0A1 hB0A2 hB0A3 hB0A4
      hA13 hA14 hA23 hA24 hA15 hA25 hA35 hA45 hnc13 hnc14 hnc23 hnc24 hna53 hna54
  · push Not at h512
    have hW_eq6' : (Finset.univ : Finset W) = {B0, A3, A4, A1, A2, A5} := by
      rw [hW_eq6]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact hdeg_contra A3 A4 A1 A2 hW_eq6' hA34 hA12 hB0A3 hB0A4 hB0A1 hB0A2
      hA13.symm hA23.symm hA14.symm hA24.symm hA35 hA45 hA15 hA25
      (fun Z hZ ⟨h1, h2⟩ => hnc13 Z hZ ⟨h2, h1⟩)
      (fun Z hZ ⟨h1, h2⟩ => hnc23 Z hZ ⟨h2, h1⟩)
      (fun Z hZ ⟨h1, h2⟩ => hnc14 Z hZ ⟨h2, h1⟩)
      (fun Z hZ ⟨h1, h2⟩ => hnc24 Z hZ ⟨h2, h1⟩)
      h512.1 h512.2

open scoped Classical in
private lemma no_W6_octahedron
    {V : Type} {G T U : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    {Q : SimpleGraph T.ConnectedComponent} [Fintype T.ConnectedComponent] [DecidableRel Q.Adj]
    (hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t)
    (hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t))
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 4)
    (hdeg3 : ∀ v : V, G.degree v = 3 →
      ∃ a b u : V, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧ G.degree u = 3)
    (hdeg4 : ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d))
    (hU_deg3 : ∀ x y : V, U.Adj x y → G.degree x = 3 ∧ G.degree y = 3)
    (hU_func : ∀ x y₁ y₂ : V, U.Adj x y₁ → U.Adj x y₂ → y₁ = y₂)
    (hnoU_in : ∀ u v : V, T.Reachable u v → ¬ U.Adj u v)
    (huniqU : ∀ u1 u2 v1 v2 : V,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2)
    (hQ_adj_iff : ∀ B₁ B₂ : T.ConnectedComponent,
      Q.Adj B₁ B₂ ↔ B₁ ≠ B₂ ∧ ∃ x y : V, x ∈ B₁.supp ∧ y ∈ B₂.supp ∧ U.Adj x y)
    (hQ_deg : ∀ B : T.ConnectedComponent,
      Q.degree B = (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card)
    (hB_info : ∀ B : T.ConnectedComponent,
      Fintype.card ↥B + 3 = 2 * Q.degree B ∧ 3 ≤ Q.degree B)
    (hcomp_detour : ∀ (B : T.ConnectedComponent) (u v : V), u ∈ B.supp → v ∈ B.supp → u ≠ v →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q.degree B - 2 ∧
        ∀ k : ℕ, k ≤ r →
          ∃ (M : List V) (hne : M ≠ []),
            M.length = r + 1 + k ∧ M.head hne = u ∧ M.getLast hne = v ∧
            M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ B.supp)
    (hports_ne : ∀ {B₁ B₂ : T.ConnectedComponent} {x₁ x₂ y₁ y₂ : V},
      B₁ ≠ B₂ → y₁ ∈ B₁.supp → y₂ ∈ B₂.supp → U.Adj x₁ y₁ → U.Adj x₂ y₂ → x₁ ≠ x₂)
    (hdisjW : ∀ {A C : T.ConnectedComponent}, A ≠ C → ∀ x, x ∈ A.supp → x ∉ C.supp)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hW6eq : Fintype.card T.ConnectedComponent = 6)
    (hE12 : 12 ≤ Q.edgeFinset.card)
    (hneW : Nonempty T.ConnectedComponent)
    (hle4_all : ∀ B : T.ConnectedComponent, Q.degree B ≤ 4) : False := by
  classical
  let W := T.ConnectedComponent
  have hhand := Q.sum_degrees_eq_twice_card_edges
  have hall4 : ∀ B : W, Q.degree B = 4 := by
    have hle4 : ∀ B : W, Q.degree B ≤ 4 := fun B => by
      exact hle4_all B
    intro B
    by_contra hne4
    have hle3 : Q.degree B ≤ 3 := by have := hle4 B; omega
    have hsp := Finset.add_sum_erase Finset.univ (fun x : W => Q.degree x) (Finset.mem_univ B)
    have hrest : ∑ x ∈ Finset.univ.erase B, Q.degree x ≤ 20 := by
      calc ∑ x ∈ Finset.univ.erase B, Q.degree x
          ≤ ∑ _x ∈ Finset.univ.erase B, 4 := Finset.sum_le_sum (fun x _ => hle4 x)
        _ = 20 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ B), Finset.card_univ, hW6eq]; norm_num
    have hhandW : ∑ x : W, Q.degree x = 2 * Q.edgeFinset.card := hhand
    omega
  -- Every vertex B has a unique non-neighbor opp B ≠ B!
  have hopp_ex : ∀ B : W, ∃ C : W, C ≠ B ∧ ¬ Q.Adj B C ∧
      ∀ D : W, D ≠ B → ¬ Q.Adj B D → D = C := by
    intro B
    have hBn : B ∉ Q.neighborFinset B := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset B B).mp h)
    have hc1 : (Finset.univ \ insert B (Q.neighborFinset B)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW6eq,
        Finset.card_insert_of_notMem hBn, SimpleGraph.card_neighborFinset_eq_degree, hall4 B]
    obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hc1
    have hC_in : C ∈ Finset.univ \ insert B (Q.neighborFinset B) := hCeq.symm ▸ Finset.mem_singleton_self C
    have hCnot := (Finset.mem_sdiff.mp hC_in).2
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hCnot
    refine ⟨C, hCnot.1, hCnot.2, fun D hDB hnBD => ?_⟩
    have hD_in : D ∈ Finset.univ \ insert B (Q.neighborFinset B) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hDB, hnBD]⟩
    exact Finset.mem_singleton.mp (hCeq ▸ hD_in)
  -- Key bowtie property on the octahedron: at every B : W, any two distinct non-adjacent neighbors
  -- X, Y ∈ N(B) MUST have their ports px, py ∈ B.supp adjacent in G!
  have hbow_opp_adj : ∀ (B X Y : W) (px ux py uy : V),
      X ≠ Y → ¬ Q.Adj X Y →
      px ∈ B.supp → ux ∈ X.supp → U.Adj px ux →
      py ∈ B.supp → uy ∈ Y.supp → U.Adj py uy →
      G.Adj px py := by
    intro B X Y px ux py uy hXY hnXY hpxB huxX hUx hpyB huyY hUy
    -- B has 5 vertices: 1 deg-4 bowtie v4 and 4 deg-3 ports a, b, c, d with a~b and c~d!
    have hB_card : Fintype.card ↥B = 5 := by have := (hB_info B).1; have := hall4 B; omega
    have hB_d3_cnt : (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card = 4 := by
      rw [← hQ_deg B, hall4 B]
    have hB_d4_cnt : (Finset.univ.filter (fun x : ↥B => G.degree x.val = 4)).card = 1 := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3))
          (Finset.univ.filter (fun x : ↥B => G.degree x.val = 4)) :=
        Finset.disjoint_filter.mpr (fun _ _ h3 h4 => by omega)
      have hun : Finset.univ.filter (fun x : ↥B => G.degree x.val = 3) ∪
          Finset.univ.filter (fun x : ↥B => G.degree x.val = 4) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hdeg x.val
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, hB_card, hB_d3_cnt] at hc; omega
    obtain ⟨sv4, hsv4_eq⟩ := Finset.card_eq_one.mp hB_d4_cnt
    let v4 : V := sv4.val
    have hv4_B : v4 ∈ B.supp := sv4.property
    have hsv4_m : sv4 ∈ Finset.univ.filter (fun x : ↥B => G.degree x.val = 4) :=
      hsv4_eq.symm ▸ Finset.mem_singleton_self sv4
    have hv4_4 : G.degree v4 = 4 := (Finset.mem_filter.mp hsv4_m).2
    have hother3 : ∀ z : V, z ∈ B.supp → z ≠ v4 → G.degree z = 3 := by
      intro z hz hzne
      rcases hdeg z with h3 | h4
      · exact h3
      · exfalso
        have hm : (⟨z, hz⟩ : ↥B) ∈ Finset.univ.filter (fun q : ↥B => G.degree q.val = 4) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
        rw [hsv4_eq, Finset.mem_singleton] at hm
        exact hzne (congrArg Subtype.val hm)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
      hv4a, hv4b, hv4c, hv4d, hab_e, hcd_e, _, _, _, _, _⟩ := hdeg4 v4 hv4_4
    have hmemB : ∀ q : V, T.Adj v4 q → q ∈ B.supp := fun q hTq => by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv4_B ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hTq.reachable.symm).trans hv4_B
    have haB : a ∈ B.supp := hmemB a ((hTdef _ _).2 ⟨hv4a, b, hv4b, hab_e⟩)
    have hbB : b ∈ B.supp := hmemB b ((hTdef _ _).2 ⟨hv4b, a, hv4a, hab_e.symm⟩)
    have hcB : c ∈ B.supp := hmemB c ((hTdef _ _).2 ⟨hv4c, d, hv4d, hcd_e⟩)
    have hdB : d ∈ B.supp := hmemB d ((hTdef _ _).2 ⟨hv4d, c, hv4c, hcd_e.symm⟩)
    -- For any wing pair (p1, p2) ∈ {(a, b), (c, d)}, their Q-neighbors B1, B2 CANNOT be adjacent in Q (else C8)!
    have hwing_nadj : ∀ (p1 p2 : V), p1 ∈ B.supp → p2 ∈ B.supp → p1 ≠ p2 →
        p1 ≠ v4 → p2 ≠ v4 → G.Adj v4 p1 → G.Adj v4 p2 → G.Adj p1 p2 →
        ∀ (B1 B2 : W) (u1 u2 : V), u1 ∈ B1.supp → u2 ∈ B2.supp →
          U.Adj p1 u1 → U.Adj p2 u2 → ¬ Q.Adj B1 B2 := by
      intro p1 p2 hp1B hp2B hp12 hp1v hp2v hv1 hv2 hp1p2 B1 B2 u1 u2 hu1B hu2B hU1 hU2 hQ12
      have hB_B1 : B ≠ B1 := fun h => hnoU_in p1 u1 (by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B p1).1 hp1B).trans
          (h.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B1 u1).1 hu1B).symm)) hU1
      have hB_B2 : B ≠ B2 := fun h => hnoU_in p2 u2 (by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B p2).1 hp2B).trans
          (h.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B2 u2).1 hu2B).symm)) hU2
      obtain ⟨hB12, x12, y21, hx12, hy21, hU12⟩ := (hQ_adj_iff _ _).1 hQ12
      have hne1 : u1 ≠ x12 := hports_ne hB_B2 hp1B hy21 hU1.symm hU12
      have hne2 : y21 ≠ u2 := hports_ne hB_B1.symm hx12 hp2B hU12.symm hU2.symm
      obtain ⟨r1, hr1_pos, hr1_le, hexp1⟩ := hcomp_detour B1 u1 x12 hu1B hx12 hne1
      obtain ⟨r2, hr2_pos, hr2_le, hexp2⟩ := hcomp_detour B2 y21 u2 hy21 hu2B hne2
      have hr1_2 : r1 ≤ 2 := by have := hall4 B1; omega
      have hr2_2 : r2 ≤ 2 := by have := hall4 B2; omega
      let delta := 4 - (r1 + r2)
      let k0 := min delta 1
      let k1 := min (delta - k0) r1
      let k2 := delta - k0 - k1
      have hk0 : k0 ≤ 1 := Nat.min_le_right _ _
      have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
      have hk2 : k2 ≤ r2 := by omega
      have hksum : k0 + k1 + k2 = delta := by omega
      have hexp0 : ∃ (M0 : List V) (hne0 : M0 ≠ []),
          M0.length = 2 + k0 ∧ M0.head hne0 = p2 ∧ M0.getLast hne0 = p1 ∧
          M0.Nodup ∧ M0.IsChain G.Adj ∧ ∀ z ∈ M0, z ∈ B.supp := by
        by_cases h0 : k0 = 0
        · refine ⟨[p2, p1], List.cons_ne_nil _ _, by simp [h0], rfl, rfl,
            by simp [hp12.symm], by simp [hp1p2.symm], ?_⟩
          intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> assumption
        · have h1 : k0 = 1 := by omega
          refine ⟨[p2, v4, p1], List.cons_ne_nil _ _, by simp [h1], rfl, rfl, ?_, ?_, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hp2v, hp12.symm⟩, hp1v.symm⟩
          · simp [hv2.symm, hv1]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
      obtain ⟨M0, hne0, hlen0, hh0, hl0, hnd0, hch0, hBm⟩ := hexp0
      obtain ⟨M1, hne1', hlen1, hh1, hl1, hnd1, hch1, hB1m⟩ := hexp1 k1 hk1
      obtain ⟨M2, hne2', hlen2, hh2, hl2, hnd2, hch2, hB2m⟩ := hexp2 k2 hk2
      let M01 := M0 ++ M1
      let M := M01 ++ M2
      have hne01 : M01 ≠ [] := List.append_ne_nil_of_left_ne_nil hne0 _
      have hneM : M ≠ [] := List.append_ne_nil_of_left_ne_nil hne01 _
      have hlenM : M.length = 8 := by
        simp only [M, M01, List.length_append, hlen0, hlen1, hlen2]; omega
      have hnd01 : M01.Nodup := List.nodup_append.mpr
        ⟨hnd0, hnd1, fun z hz0 w hw1 hzw => hdisjW hB_B1 z (hBm z hz0) (hzw ▸ hB1m w hw1)⟩
      have hndM : M.Nodup := List.nodup_append.mpr ⟨hnd01, hnd2, fun z hz01 w hw2 hzw => by
        rcases List.mem_append.mp hz01 with hz0 | hz1
        · exact hdisjW hB_B2 z (hBm z hz0) (hzw ▸ hB2m w hw2)
        · exact hdisjW hB12 z (hB1m z hz1) (hzw ▸ hB2m w hw2)⟩
      have hch01 : M01.IsChain G.Adj := append_chain_list hne0 hne1' hch0 hch1 (by rw [hl0, hh1]; exact ((hUdef _ _).1 hU1).1)
      have hchM : M.IsChain G.Adj := append_chain_list hne01 hne2' hch01 hch2
        (by rw [List.getLast_append_of_ne_nil _ hne1', hl1, hh2]; exact ((hUdef _ _).1 hU12).1)
      have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
        rw [List.getLast_append_of_ne_nil _ hne2', List.head_append_of_ne_nil hne01,
          List.head_append_of_ne_nil hne0, hl2, hh0]
        exact ((hUdef _ _).1 hU2).1.symm
      obtain ⟨w0, c0, hc0, hclen0⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
      exact hnopow ⟨3, w0, c0, by omega, hc0, by norm_num; omega⟩
    -- px and py are deg-3 ports in B = {v4, a, b, c, d}, so px, py ∈ {a, b, c, d}!
    have hB_elems : ∀ z : V, z ∈ B.supp → z = v4 ∨ z = a ∨ z = b ∨ z = c ∨ z = d := by
      have hS : ({⟨v4, hv4_B⟩, ⟨a, haB⟩, ⟨b, hbB⟩, ⟨c, hcB⟩, ⟨d, hdB⟩} : Finset ↥B) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_univ, hB_card,
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hv4a.ne, hv4b.ne, hv4c.ne, hv4d.ne]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hbc, hbd]),
          Finset.card_pair (by simp [Subtype.ext_iff, hcd])]
      intro z hz
      have hm : (⟨z, hz⟩ : ↥B) ∈ ({⟨v4, hv4_B⟩, ⟨a, haB⟩, ⟨b, hbB⟩, ⟨c, hcB⟩, ⟨d, hdB⟩} : Finset ↥B) :=
        hS.symm ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hm; exact hm
    have hpx3 : G.degree px = 3 := (hU_deg3 px ux hUx).1
    have hpy3 : G.degree py = 3 := (hU_deg3 py uy hUy).1
    have hpx_in : px = a ∨ px = b ∨ px = c ∨ px = d := by
      rcases hB_elems px hpxB with rfl | h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hpy_in : py = a ∨ py = b ∨ py = c ∨ py = d := by
      rcases hB_elems py hpyB with rfl | h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    -- Mate components of a, b, c, d: Ba ≁ Bb and Bc ≁ Bd, and all 4 are distinct!
    obtain ⟨_, ua, hUa, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 (hother3 a haB hv4a.ne.symm)
    obtain ⟨_, ub, hUb, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 (hother3 b hbB hv4b.ne.symm)
    obtain ⟨_, uc, hUc, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 (hother3 c hcB hv4c.ne.symm)
    obtain ⟨_, ud, hUd, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 (hother3 d hdB hv4d.ne.symm)
    let Ba : W := T.connectedComponentMk ua
    let Bb : W := T.connectedComponentMk ub
    let Bc : W := T.connectedComponentMk uc
    let Bd : W := T.connectedComponentMk ud
    have hport_comp : ∀ (p u : V) (K : W), p ∈ B.supp → u ∈ K.supp → U.Adj p u →
        ∀ (u' : V), U.Adj p u' → K = T.connectedComponentMk u' := by
      intro p u K _ huK hUpu u' hUpu'
      have hu_eq : u = u' := hU_func p u u' hUpu hUpu'
      rw [← hu_eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff K u).1 huK).symm
    have hnab : ¬ Q.Adj Ba Bb := hwing_nadj a b haB hbB hab hv4a.ne.symm hv4b.ne.symm hv4a hv4b hab_e
      Ba Bb ua ub ((SimpleGraph.ConnectedComponent.mem_supp_iff Ba ua).2 rfl)
      ((SimpleGraph.ConnectedComponent.mem_supp_iff Bb ub).2 rfl) hUa hUb
    have hncd : ¬ Q.Adj Bc Bd := hwing_nadj c d hcB hdB hcd hv4c.ne.symm hv4d.ne.symm hv4c hv4d hcd_e
      Bc Bd uc ud ((SimpleGraph.ConnectedComponent.mem_supp_iff Bc uc).2 rfl)
      ((SimpleGraph.ConnectedComponent.mem_supp_iff Bd ud).2 rfl) hUc hUd
    have hB_dist : ∀ (p q u v : V), p ∈ B.supp → q ∈ B.supp → p ≠ q →
        U.Adj p u → U.Adj q v → T.connectedComponentMk u ≠ T.connectedComponentMk v := by
      intro p q u v hpB hqB hpq hUpu hUqv heq
      have hdisj : ¬ T.Reachable p u := fun hr => hnoU_in p u hr hUpu
      have hpq_r : T.Reachable p q := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B p).1 hpB).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff B q).1 hqB).symm
      exact hpq (huniqU p q u v hdisj hpq_r (SimpleGraph.ConnectedComponent.eq.mp heq) hUpu hUqv).1
    have hBab : Ba ≠ Bb := hB_dist a b ua ub haB hbB hab hUa hUb
    have hBac : Ba ≠ Bc := hB_dist a c ua uc haB hcB hac hUa hUc
    have hBad : Ba ≠ Bd := hB_dist a d ua ud haB hdB had hUa hUd
    have hBbc : Bb ≠ Bc := hB_dist b c ub uc hbB hcB hbc hUb hUc
    have hBbd : Bb ≠ Bd := hB_dist b d ub ud hbB hdB hbd hUb hUd
    have hBcd : Bc ≠ Bd := hB_dist c d uc ud hcB hdB hcd hUc hUd
    -- By unique non-neighbor: Ba's unique non-neighbor is Bb, so Ba ~ Bc and Ba ~ Bd; similarly Bb ~ Bc, Bb ~ Bd!
    have huniq_nadj : ∀ P Q1 Q2 : W, Q1 ≠ P → Q2 ≠ P → ¬ Q.Adj P Q1 → ¬ Q.Adj P Q2 → Q1 = Q2 := by
      intro P Q1 Q2 h1 h2 hn1 hn2
      obtain ⟨C, _, _, hC⟩ := hopp_ex P
      exact (hC Q1 h1 hn1).trans (hC Q2 h2 hn2).symm
    rcases hpx_in with h1 | h1 | h1 | h1 <;> rcases hpy_in with h2 | h2 | h2 | h2
    · exact (hXY ((hport_comp a ux X haB huxX (h1 ▸ hUx) ua hUa).trans (hport_comp a uy Y haB huyY (h2 ▸ hUy) ua hUa).symm)).elim
    · exact h1.symm ▸ h2.symm ▸ hab_e
    · exfalso
      have hXeq := hport_comp a ux X haB huxX (h1 ▸ hUx) ua hUa
      have hYeq := hport_comp c uy Y hcB huyY (h2 ▸ hUy) uc hUc
      rw [hXeq, hYeq] at hnXY
      exact hBbc (huniq_nadj Ba Bb Bc hBab.symm hBac.symm hnab hnXY)
    · exfalso
      have hXeq := hport_comp a ux X haB huxX (h1 ▸ hUx) ua hUa
      have hYeq := hport_comp d uy Y hdB huyY (h2 ▸ hUy) ud hUd
      rw [hXeq, hYeq] at hnXY
      exact hBbd (huniq_nadj Ba Bb Bd hBab.symm hBad.symm hnab hnXY)
    · exact h1.symm ▸ h2.symm ▸ hab_e.symm
    · exact (hXY ((hport_comp b ux X hbB huxX (h1 ▸ hUx) ub hUb).trans (hport_comp b uy Y hbB huyY (h2 ▸ hUy) ub hUb).symm)).elim
    · exfalso
      have hXeq := hport_comp b ux X hbB huxX (h1 ▸ hUx) ub hUb
      have hYeq := hport_comp c uy Y hcB huyY (h2 ▸ hUy) uc hUc
      rw [hXeq, hYeq] at hnXY
      exact hBac (huniq_nadj Bb Ba Bc hBab hBbc.symm (fun h => hnab h.symm) hnXY)
    · exfalso
      have hXeq := hport_comp b ux X hbB huxX (h1 ▸ hUx) ub hUb
      have hYeq := hport_comp d uy Y hdB huyY (h2 ▸ hUy) ud hUd
      rw [hXeq, hYeq] at hnXY
      exact hBad (huniq_nadj Bb Ba Bd hBab hBbd.symm (fun h => hnab h.symm) hnXY)
    · exfalso
      have hXeq := hport_comp c ux X hcB huxX (h1 ▸ hUx) uc hUc
      have hYeq := hport_comp a uy Y haB huyY (h2 ▸ hUy) ua hUa
      rw [hXeq, hYeq] at hnXY
      exact hBad.symm (huniq_nadj Bc Bd Ba hBcd.symm hBac hncd hnXY)
    · exfalso
      have hXeq := hport_comp c ux X hcB huxX (h1 ▸ hUx) uc hUc
      have hYeq := hport_comp b uy Y hbB huyY (h2 ▸ hUy) ub hUb
      rw [hXeq, hYeq] at hnXY
      exact hBbd.symm (huniq_nadj Bc Bd Bb hBcd.symm hBbc hncd hnXY)
    · exact (hXY ((hport_comp c ux X hcB huxX (h1 ▸ hUx) uc hUc).trans (hport_comp c uy Y hcB huyY (h2 ▸ hUy) uc hUc).symm)).elim
    · exact h1.symm ▸ h2.symm ▸ hcd_e
    · exfalso
      have hXeq := hport_comp d ux X hdB huxX (h1 ▸ hUx) ud hUd
      have hYeq := hport_comp a uy Y haB huyY (h2 ▸ hUy) ua hUa
      rw [hXeq, hYeq] at hnXY
      exact hBac.symm (huniq_nadj Bd Bc Ba hBcd hBad (fun h => hncd h.symm) hnXY)
    · exfalso
      have hXeq := hport_comp d ux X hdB huxX (h1 ▸ hUx) ud hUd
      have hYeq := hport_comp b uy Y hbB huyY (h2 ▸ hUy) ub hUb
      rw [hXeq, hYeq] at hnXY
      exact hBbc.symm (huniq_nadj Bd Bc Bb hBcd hBbd (fun h => hncd h.symm) hnXY)
    · exact h1.symm ▸ h2.symm ▸ hcd_e.symm
    · exact (hXY ((hport_comp d ux X hdB huxX (h1 ▸ hUx) ud hUd).trans (hport_comp d uy Y hdB huyY (h2 ▸ hUy) ud hUd).symm)).elim
  -- Now build the explicit 8-cycle on the octahedron 4-cycle x1 - y1 - x2 - y2 - x1!
  obtain ⟨x1⟩ := hneW
  obtain ⟨x2, hx21, hnx12, hx1_uniq⟩ := hopp_ex x1
  obtain ⟨y1, hy1_mem⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hall4 x1]; omega : 0 < (Q.neighborFinset x1).card)
  have hQx1y1 : Q.Adj x1 y1 := (Q.mem_neighborFinset x1 y1).mp hy1_mem
  obtain ⟨y2, hy21, hny12, hy1_uniq⟩ := hopp_ex y1
  have hy2x1 : y2 ≠ x1 := fun h => hny12 (h ▸ hQx1y1.symm)
  have hQx2y1 : Q.Adj x2 y1 := by
    by_contra hna
    obtain ⟨_, _, _, hx2_uniq⟩ := hopp_ex x2
    have hy1x2 : y1 ≠ x2 := fun h => hnx12 (h ▸ hQx1y1)
    exact (Q.ne_of_adj hQx1y1) ((hx2_uniq x1 hx21.symm (fun h => hnx12 h.symm)).trans (hx2_uniq y1 hy1x2 hna).symm)
  have hy2x2 : y2 ≠ x2 := fun h => hny12 (h ▸ hQx2y1.symm)
  have hQx1y2 : Q.Adj x1 y2 := by
    by_contra hna
    exact hy2x2 (hx1_uniq y2 hy2x1 hna)
  have hQx2y2 : Q.Adj x2 y2 := by
    by_contra hna
    obtain ⟨_, _, _, hx2_uniq⟩ := hopp_ex x2
    exact hy2x1.symm ((hx2_uniq x1 hx21.symm (fun h => hnx12 h.symm)).trans (hx2_uniq y2 hy2x2 hna).symm)
  obtain ⟨_, p1, q1, hp1_x1, hq1_y1, hU_p1q1⟩ := (hQ_adj_iff _ _).1 hQx1y1
  obtain ⟨_, q2, r1, hq2_y1, hr1_x2, hU_q2r1⟩ := (hQ_adj_iff _ _).1 hQx2y1.symm
  obtain ⟨_, r2, s1, hr2_x2, hs1_y2, hU_r2s1⟩ := (hQ_adj_iff _ _).1 hQx2y2
  obtain ⟨_, s2, p2, hs2_y2, hp2_x1, hU_s2p2⟩ := (hQ_adj_iff _ _).1 hQx1y2.symm
  have hp2p1 : G.Adj p2 p1 := hbow_opp_adj x1 y2 y1 p2 s2 p1 q1 hy21 (fun h => hny12 h.symm)
    hp2_x1 hs2_y2 hU_s2p2.symm hp1_x1 hq1_y1 hU_p1q1
  have hq1q2 : G.Adj q1 q2 := hbow_opp_adj y1 x1 x2 q1 p1 q2 r1 hx21.symm hnx12
    hq1_y1 hp1_x1 hU_p1q1.symm hq2_y1 hr1_x2 hU_q2r1
  have hr1r2 : G.Adj r1 r2 := hbow_opp_adj x2 y1 y2 r1 q2 r2 s1 hy21.symm hny12
    hr1_x2 hq2_y1 hU_q2r1.symm hr2_x2 hs1_y2 hU_r2s1
  have hs1s2 : G.Adj s1 s2 := hbow_opp_adj y2 x2 x1 s1 r2 s2 p2 hx21 (fun h => hnx12 h.symm)
    hs1_y2 hr2_x2 hU_r2s1.symm hs2_y2 hp2_x1 hU_s2p2
  let M : List V := [p2, p1, q1, q2, r1, r2, s1, s2]
  have hx1y1 : x1 ≠ y1 := Q.ne_of_adj hQx1y1
  have hx1y2 : x1 ≠ y2 := hy2x1.symm
  have hy1x2 : y1 ≠ x2 := (Q.ne_of_adj hQx2y1).symm
  have hx2y2 : x2 ≠ y2 := hy2x2.symm
  have hne_comp : ∀ {B1 B2 : W} {u v : V}, B1 ≠ B2 → u ∈ B1.supp → v ∈ B2.supp → u ≠ v :=
    fun hne hu hv heq => hdisjW hne _ hu (heq ▸ hv)
  have hndM : M.Nodup := by
    simp only [M, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hp2p1.ne, hne_comp hx1y1 hp2_x1 hq1_y1, hne_comp hx1y1 hp2_x1 hq2_y1,
        hne_comp hx21.symm hp2_x1 hr1_x2, hne_comp hx21.symm hp2_x1 hr2_x2,
        hne_comp hx1y2 hp2_x1 hs1_y2, hne_comp hx1y2 hp2_x1 hs2_y2⟩,
      ⟨hne_comp hx1y1 hp1_x1 hq1_y1, hne_comp hx1y1 hp1_x1 hq2_y1,
        hne_comp hx21.symm hp1_x1 hr1_x2, hne_comp hx21.symm hp1_x1 hr2_x2,
        hne_comp hx1y2 hp1_x1 hs1_y2, hne_comp hx1y2 hp1_x1 hs2_y2⟩,
      ⟨hq1q2.ne, hne_comp hy1x2 hq1_y1 hr1_x2, hne_comp hy1x2 hq1_y1 hr2_x2,
        hne_comp hy21.symm hq1_y1 hs1_y2, hne_comp hy21.symm hq1_y1 hs2_y2⟩,
      ⟨hne_comp hy1x2 hq2_y1 hr1_x2, hne_comp hy1x2 hq2_y1 hr2_x2,
        hne_comp hy21.symm hq2_y1 hs1_y2, hne_comp hy21.symm hq2_y1 hs2_y2⟩,
      ⟨hr1r2.ne, hne_comp hx2y2 hr1_x2 hs1_y2, hne_comp hx2y2 hr1_x2 hs2_y2⟩,
      ⟨hne_comp hx2y2 hr2_x2 hs1_y2, hne_comp hx2y2 hr2_x2 hs2_y2⟩,
      hs1s2.ne⟩
  have hchM : M.IsChain G.Adj := by
    simp [M, hp2p1, ((hUdef _ _).1 hU_p1q1).1, hq1q2, ((hUdef _ _).1 hU_q2r1).1, hr1r2, ((hUdef _ _).1 hU_r2s1).1, hs1s2]
  have hwrap : G.Adj (M.getLast (List.cons_ne_nil _ _)) (M.head (List.cons_ne_nil _ _)) := ((hUdef _ _).1 hU_s2p2).1
  obtain ⟨w0, c0, hc0, hclen0⟩ := cycle_of_chain_list M (List.cons_ne_nil _ _) (by simp [M]) hndM hchM hwrap
  exact hnopow ⟨3, w0, c0, by omega, hc0, by norm_num; exact hclen0⟩

/-- Extended unified claw-free cactus quotient theorem (covering both cubic and non-cubic
claw-free `{C_4, 2^k}`-free graphs with `deg ∈ {3, 4}` and `∃ v, deg v = 3`):
gives general `L`-cycle lift `[L + R, L + 2R]`, sharp degree-sum bounds on `C_3 (≥ 12)`,
`C_4 (≥ 13)`, `C_6 (≥ 23)`, `C_7 (≥ 24)`, `C_8 (≥ 25)`, cubic quotient `|V| = 3|W|` avoiding
`C_3, C_4, C_6, C_7, C_8, C_11..C_16`, and non-cubic analytic bounds `6 ≤ |W|` and `27 ≤ |V|`. -/
theorem exists_clawfree_cactus_quotient_ext
    {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 4)
    (hdeg3 : ∀ v : V, G.degree v = 3 →
      ∃ a b u : V, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v u ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = u) ∧
        (∀ t, ¬ (G.Adj v t ∧ G.Adj u t)) ∧ G.degree u = 3)
    (hdeg4 : ∀ v : V, G.degree v = 4 →
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d ∧
        (∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c ∨ w = d))
    (hd3_ex : ∃ v : V, G.degree v = 3)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧
      3 ≤ Q.minDegree ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R)) ∧
      ((∀ v : V, G.degree v = 3) →
        (∀ B : W, Q.degree B = 3) ∧ Fintype.card V = 3 * Fintype.card W ∧
        ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
          c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
          c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13) ∧
      ((∃ v : V, G.degree v = 4) →
        (∃ B : W, 4 ≤ Q.degree B) ∧
        7 ≤ Fintype.card W ∧
        27 ≤ Fintype.card V ∧
        3 * Fintype.card W + 2 ≤ Fintype.card V ∧
        (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V)) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
        12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
        23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 7 →
        24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 8 →
        25 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) := by
  classical
  let T : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t
      symm := ⟨fun _ _ ⟨hxy, t, hxt, hyt⟩ => ⟨hxy.symm, t, hyt, hxt⟩⟩
      loopless := ⟨fun _ ⟨hxx, _⟩ => G.loopless.irrefl _ hxx⟩ }
  let U : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t)
      symm := ⟨fun _ _ ⟨hxy, hno⟩ => ⟨hxy.symm, fun t ⟨hyt, hxt⟩ => hno t ⟨hxt, hyt⟩⟩⟩
      loopless := ⟨fun _ ⟨hxx, _⟩ => G.loopless.irrefl _ hxx⟩ }
  have hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ t : V, G.Adj x t ∧ G.Adj y t :=
    fun _ _ => Iff.rfl
  have hUdef : ∀ x y : V, U.Adj x y ↔ G.Adj x y ∧ ∀ t : V, ¬ (G.Adj x t ∧ G.Adj y t) :=
    fun _ _ => Iff.rfl
  have hTsub : ∀ a b, T.Adj a b → G.Adj a b := fun _ _ h => h.1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b ⟨hab, z, haz, hbz⟩
    exact ⟨z, ⟨haz, b, hab, hbz.symm⟩, ⟨hbz.symm, a, haz.symm, hab.symm⟩⟩
  have hU_deg3 : ∀ x y : V, U.Adj x y → G.degree x = 3 ∧ G.degree y = 3 := by
    intro x y hU
    have hx : G.degree x = 3 := by
      rcases hdeg x with hx3 | hx4
      · exact hx3
      · exact ((deg4_T_U_structure hTdef hUdef hdeg4 hx4).2 y hU).elim
    have hy : G.degree y = 3 := by
      rcases hdeg y with hy3 | hy4
      · exact hy3
      · exact ((deg4_T_U_structure hTdef hUdef hdeg4 hy4).2 x hU.symm).elim
    exact ⟨hx, hy⟩
  have hU_func : ∀ x y₁ y₂ : V, U.Adj x y₁ → U.Adj x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    obtain ⟨_, u, _, _, huniq⟩ := deg3_T_U_structure hTdef hUdef hdeg3 (hU_deg3 x y₁ h1).1
    exact (huniq y₁ h1).trans (huniq y₂ h2).symm
  have hnoU_in : ∀ u v : V, T.Reachable u v → ¬ U.Adj u v :=
    no_U_edge_within_T_component hTdef hUdef hc4 hnopow
  have huniqU : ∀ u1 u2 v1 v2 : V,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 :=
    unique_U_edge_between_T_components hTdef hUdef hc4 hnopow
  let W : Type := T.ConnectedComponent
  have hmk_surj : Function.Surjective T.connectedComponentMk := by
    intro B
    obtain ⟨v, hv⟩ := B.nonempty_supp
    exact ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff B v).1 hv⟩
  let : Fintype W := Fintype.ofSurjective T.connectedComponentMk hmk_surj
  let Q : SimpleGraph W :=
    { Adj := fun B₁ B₂ => B₁ ≠ B₂ ∧ ∃ x y : V, x ∈ B₁.supp ∧ y ∈ B₂.supp ∧ U.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hU⟩ => ⟨hne.symm, y, x, hy, hx, hU.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let : DecidableRel Q.Adj := Classical.decRel Q.Adj
  have hneW : Nonempty W := by
    obtain ⟨v3, _⟩ := hd3_ex
    exact ⟨T.connectedComponentMk v3⟩
  have hQ_deg : ∀ B : W,
      Q.degree B = (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card := by
    intro B
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hmate_ex : ∀ x : ↥B, G.degree x.val = 3 → ∃ u : V, U.Adj x.val u := by
      intro x hx3
      obtain ⟨_, u, hU, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hx3
      exact ⟨u, hU⟩
    symm
    refine Finset.card_bij
      (fun x (hx : x ∈ Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)) =>
        T.connectedComponentMk (hmate_ex x (Finset.mem_filter.mp hx).2).choose)
      ?_ ?_ ?_
    · intro x hx
      have hx3 : G.degree x.val = 3 := (Finset.mem_filter.mp hx).2
      let u := (hmate_ex x hx3).choose
      have hU : U.Adj x.val u := (hmate_ex x hx3).choose_spec
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨?_, x.val, u, x.property,
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ u).2 rfl, hU⟩
      intro heq
      have huB : u ∈ B.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff B u).2 heq.symm
      have hreach : T.Reachable x.val u := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B x.val).1 x.property).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB).symm
      exact hnoU_in x.val u hreach hU
    · intro x1 hx1 x2 hx2 heq
      have hx1_3 : G.degree x1.val = 3 := (Finset.mem_filter.mp hx1).2
      have hx2_3 : G.degree x2.val = 3 := (Finset.mem_filter.mp hx2).2
      let u1 := (hmate_ex x1 hx1_3).choose
      let u2 := (hmate_ex x2 hx2_3).choose
      have hU1 : U.Adj x1.val u1 := (hmate_ex x1 hx1_3).choose_spec
      have hU2 : U.Adj x2.val u2 := (hmate_ex x2 hx2_3).choose_spec
      have hx12 : T.Reachable x1.val x2.val := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B x1.val).1 x1.property).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff B x2.val).1 x2.property).symm
      have hu12 : T.Reachable u1 u2 := SimpleGraph.ConnectedComponent.eq.mp heq
      have hdisj : ¬ T.Reachable x1.val u1 := fun hr => hnoU_in x1.val u1 hr hU1
      have hpair := huniqU x1.val x2.val u1 u2 hdisj hx12 hu12 hU1 hU2
      exact Subtype.ext hpair.1
    · intro B' hB'
      rw [SimpleGraph.mem_neighborFinset] at hB'
      obtain ⟨_, x, y, hxB, hyB', hUxy⟩ := hB'
      have hx3 : G.degree x = 3 := (hU_deg3 x y hUxy).1
      let x' : ↥B := ⟨x, hxB⟩
      have hx'_mem : x' ∈ Finset.univ.filter (fun z : ↥B => G.degree z.val = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩
      refine ⟨x', hx'_mem, ?_⟩
      have hUchoose : U.Adj x (hmate_ex x' hx3).choose := (hmate_ex x' hx3).choose_spec
      have hy_eq : (hmate_ex x' hx3).choose = y := hU_func x _ y hUchoose hUxy
      rw [hy_eq]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff B' y).1 hyB'
  have hB_info : ∀ B : W,
      Fintype.card ↥B + 3 = 2 * Q.degree B ∧
      3 ≤ Q.degree B ∧
      ((B.toSimpleGraph.cliqueFinset 3).card = Q.degree B - 2) ∧
      ((∃ x : ↥B, G.degree x.val = 4) → 4 ≤ Q.degree B) ∧
      ((∀ x : ↥B, G.degree x.val = 3) → Q.degree B = 3) := by
    intro B
    obtain ⟨_, _, hp_eq, hb_eq, hcard_p, hp3, hp4⟩ :=
      component_counts hc4 hTdef hUdef hdeg hdeg3 hdeg4 hnopow B
    have hdeg_eq : Q.degree B = (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card :=
      hQ_deg B
    rw [hdeg_eq]
    refine ⟨hcard_p, hp3, by omega, hp4, ?_⟩
    intro hall3
    have hb0 : (Finset.univ.filter (fun x : ↥B => G.degree x.val = 4)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; have := hall3 x; omega
    omega
  have hcomp_detour : ∀ (B : W) (u v : V), u ∈ B.supp → v ∈ B.supp → u ≠ v →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q.degree B - 2 ∧
        ∀ k : ℕ, k ≤ r →
          ∃ (M : List V) (hne : M ≠ []),
            M.length = r + 1 + k ∧
            M.head hne = u ∧ M.getLast hne = v ∧
            M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ B.supp := by
    intro B u v huB hvB huv
    have hreach : T.Reachable u v := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff B v).1 hvB).symm
    obtain ⟨r, hr_ne, _, ⟨S, hScard, hSprop⟩, hexp⟩ :=
      exists_detour_expanded_chain G T hTsub hTtri (hc4_to_or hc4) hreach
    have hr_pos : 1 ≤ r := hr_ne huv
    have hr_le : r ≤ (B.toSimpleGraph.cliqueFinset 3).card := by
      rw [← hScard]
      let lift : Finset V → Finset ↥B := fun s => Finset.univ.filter (fun x : ↥B => x.val ∈ s)
      refine Finset.card_le_card_of_injOn lift ?_ ?_
      · intro s hs
        obtain ⟨hcl, hsrch⟩ := hSprop s hs
        rw [Finset.mem_coe, SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          exact hcl.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (fun h => hxy (Subtype.ext h))
        · have hcard_lift : (lift s).card = s.card := by
            refine Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
              (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_)
            have hyB : y ∈ B.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
                ← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
              exact SimpleGraph.ConnectedComponent.eq.mpr (hsrch y hy).symm
            exact ⟨⟨y, hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
          rw [hcard_lift, hcl.2]
      · intro s1 hs1 s2 hs2 heq
        ext y; constructor
        · intro hy
          have hyB : y ∈ B.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              ← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hSprop s1 hs1).2 y hy).symm
          have hmem1 : (⟨y, hyB⟩ : ↥B) ∈ lift s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [heq] at hmem1; exact (Finset.mem_filter.mp hmem1).2
        · intro hy
          have hyB : y ∈ B.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              ← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hSprop s2 hs2).2 y hy).symm
          have hmem2 : (⟨y, hyB⟩ : ↥B) ∈ lift s2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [← heq] at hmem2; exact (Finset.mem_filter.mp hmem2).2
    have hr_le_deg : r ≤ Q.degree B - 2 := by have := (hB_info B).2.2.1; omega
    refine ⟨r, hr_pos, hr_le_deg, fun k hk => ?_⟩
    obtain ⟨M, hne, hlen, hh, hl, hnd, hch, hrch⟩ := hexp k hk
    refine ⟨M, hne, hlen, hh, hl, hnd, hch, fun x hx => ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      ← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
    exact SimpleGraph.ConnectedComponent.eq.mpr (hrch x hx).symm
  have hports_ne : ∀ {B₁ B₂ : W} {x₁ x₂ y₁ y₂ : V},
      B₁ ≠ B₂ → y₁ ∈ B₁.supp → y₂ ∈ B₂.supp → U.Adj x₁ y₁ → U.Adj x₂ y₂ → x₁ ≠ x₂ := by
    intro B₁ B₂ x₁ x₂ y₁ y₂ hBne hy₁ hy₂ hU₁ hU₂ hxeq
    subst hxeq
    have hy_eq : y₁ = y₂ := hU_func x₁ y₁ y₂ hU₁ hU₂
    subst hy_eq
    exact hBne (((SimpleGraph.ConnectedComponent.mem_supp_iff B₁ y₁).1 hy₁).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff B₂ y₁).1 hy₂))
  have hdisjW : ∀ {A C : W}, A ≠ C → ∀ x, x ∈ A.supp → x ∉ C.supp := by
    intro A C hAC x hxA hxC
    exact hAC (((SimpleGraph.ConnectedComponent.mem_supp_iff A x).1 hxA).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).1 hxC))
  have hmin : 3 ≤ Q.minDegree :=
    Q.le_minDegree_of_forall_le_degree 3 (fun B => (hB_info B).2.1)
  have hsum_V : ∑ B : W, Fintype.card ↥B = Fintype.card V := by
    let e : V ≃ Σ B : W, ↥B :=
      { toFun := fun v => ⟨T.connectedComponentMk v,
          ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ v).2 rfl⟩⟩
        invFun := fun p => p.2.val
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨B, ⟨v, hv⟩⟩
          have hB : T.connectedComponentMk v = B :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff B v).1 hv
          subst hB; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have horder_edge : Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card := by
    have hsum1 : ∑ B : W, (Fintype.card ↥B + 3) = ∑ B : W, (2 * Q.degree B) :=
      Finset.sum_congr rfl (fun B _ => (hB_info B).1)
    rw [Finset.sum_add_distrib, hsum_V, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Finset.mul_sum, Q.sum_degrees_eq_twice_card_edges] at hsum1
    omega
  -- GENERAL L-CYCLE LIFT ON Q!
  have hcycle_lift : ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
      ∃ R : ℕ, c.length ≤ R ∧
        R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R) := by
    intro w c hc
    let L := c.length
    have hL3 : 3 ≤ L := hc.three_le_length
    have hB_inj : ∀ i j, i < L → j < L → c.getVert i = c.getVert j → i = j := by
      intro i j hi hj heq
      have hnd : c.support.tail.Nodup := hc.support_nodup
      have hlen_t : c.support.tail.length = L := by simp [L]
      have hget : ∀ t (ht : t < L), c.support.tail[t]'(by omega) = c.getVert (t + 1) := by
        intro t ht
        rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · exact hj0.symm
        · have hj1 : j - 1 < L := by omega
          have hL1 : L - 1 < L := by omega
          have heq' : c.support.tail[L - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
            rw [hget (L - 1) hL1, hget (j - 1) hj1, show L - 1 + 1 = L by omega,
              show j - 1 + 1 = j by omega]
            calc c.getVert L = w := c.getVert_length
              _ = c.getVert 0 := c.getVert_zero.symm
              _ = c.getVert j := heq
          have := (List.Nodup.getElem_inj_iff hnd).mp heq'
          omega
      · by_cases hj0 : j = 0
        · subst hj0
          have hi1 : i - 1 < L := by omega
          have hL1 : L - 1 < L := by omega
          have heq' : c.support.tail[i - 1]'(by omega) = c.support.tail[L - 1]'(by omega) := by
            rw [hget (i - 1) hi1, hget (L - 1) hL1, show i - 1 + 1 = i by omega,
              show L - 1 + 1 = L by omega]
            calc c.getVert i = c.getVert 0 := heq
              _ = w := c.getVert_zero
              _ = c.getVert L := c.getVert_length.symm
          have := (List.Nodup.getElem_inj_iff hnd).mp heq'
          omega
        · have hi1 : i - 1 < L := by omega
          have hj1 : j - 1 < L := by omega
          have heq' : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
            rw [hget (i - 1) hi1, hget (j - 1) hj1, show i - 1 + 1 = i by omega,
              show j - 1 + 1 = j by omega, heq]
          have := (List.Nodup.getElem_inj_iff hnd).mp heq'
          omega
    -- Edge i -> (i+1)%L in Q
    have hadj_mod : ∀ i : ℕ, i < L → Q.Adj (c.getVert i) (c.getVert ((i + 1) % L)) := by
      intro i hi
      by_cases hi1 : i + 1 < L
      · rw [Nat.mod_eq_of_lt hi1]; exact c.adj_getVert_succ hi
      · have heq : i + 1 = L := by omega
        rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
        have := c.adj_getVert_succ hi
        rwa [heq, SimpleGraph.Walk.getVert_length] at this
    -- Extract the unique U-edge for each step i < L
    have hedge_ex : ∀ i : ℕ, i < L →
        ∃ x y : V, x ∈ (c.getVert i).supp ∧ y ∈ (c.getVert ((i + 1) % L)).supp ∧ U.Adj x y :=
      fun i hi => (hadj_mod i hi).2
    let xout : ℕ → V := fun i => if h : i < L then (hedge_ex i h).choose else Classical.choice ⟨(hd3_ex).choose⟩
    let yin : ℕ → V := fun i =>
      if h : i < L then (hedge_ex ((i + L - 1) % L) (Nat.mod_lt _ (by omega))).choose_spec.choose
      else Classical.choice ⟨(hd3_ex).choose⟩
    have hxout_spec : ∀ i (hi : i < L),
        xout i ∈ (c.getVert i).supp ∧
        yin ((i + 1) % L) ∈ (c.getVert ((i + 1) % L)).supp ∧
        U.Adj (xout i) (yin ((i + 1) % L)) := by
      intro i hi
      have hmod_lt : (i + 1) % L < L := Nat.mod_lt _ (by omega)
      have hback : ((i + 1) % L + L - 1) % L = i := by
        by_cases hi1 : i + 1 < L
        · rw [Nat.mod_eq_of_lt hi1, show i + 1 + L - 1 = i + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        · have heq : i + 1 = L := by omega
          rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [xout, yin]
      rw [dif_pos hi, dif_pos hmod_lt]
      simp only [hback]
      exact (hedge_ex i hi).choose_spec.choose_spec
    have hyin_mem : ∀ i (hi : i < L), yin i ∈ (c.getVert i).supp := by
      intro i hi
      let prev := (i + L - 1) % L
      have hp : prev < L := Nat.mod_lt _ (by omega)
      have hnext : (prev + 1) % L = i := by
        dsimp only [prev]
        by_cases hi0 : i = 0
        · subst hi0
          have hm : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show L - 1 + 1 = L by omega, Nat.mod_self]
        · have hm : (i + L - 1) % L = i - 1 := by
            rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
      have hsp := (hxout_spec prev hp).2.1
      rwa [hnext] at hsp
    have hports_diff : ∀ i (hi : i < L), yin i ≠ xout i := by
      intro i hi
      let prev := (i + L - 1) % L
      have hp : prev < L := Nat.mod_lt _ (by omega)
      have hnext_p : (prev + 1) % L = i := by
        dsimp only [prev]
        by_cases hi0 : i = 0
        · subst hi0
          have hm : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show L - 1 + 1 = L by omega, Nat.mod_self]
        · have hm : (i + L - 1) % L = i - 1 := by
            rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
      have hprev_ne_next : prev ≠ (i + 1) % L := by
        dsimp only [prev]; intro heq
        by_cases hi0 : i = 0
        · subst hi0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at heq; omega
        · by_cases hi1 : i + 1 < L
          · rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi1] at heq; omega
          · have : i + 1 = L := by omega
            rw [this, Nat.mod_self, show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at heq; omega
      have hBne : c.getVert prev ≠ c.getVert ((i + 1) % L) :=
        fun h => hprev_ne_next (hB_inj _ _ hp (Nat.mod_lt _ (by omega)) h)
      have hsp1 := hxout_spec prev hp
      rw [hnext_p] at hsp1
      have hsp2 := hxout_spec i hi
      exact hports_ne hBne hsp1.1 hsp2.2.1 hsp1.2.2.symm hsp2.2.2
    -- Apply hcomp_detour at each vertex i < L
    have hdet : ∀ i (hi : i < L),
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q.degree (c.getVert i) - 2 ∧
          ∀ k : ℕ, k ≤ r →
            ∃ (M : List V) (hne : M ≠ []),
              M.length = r + 1 + k ∧ M.head hne = yin i ∧ M.getLast hne = xout i ∧
              M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ (c.getVert i).supp :=
      fun i hi => hcomp_detour (c.getVert i) (yin i) (xout i) (hyin_mem i hi) (hxout_spec i hi).1
        (hports_diff i hi)
    let rfn : ℕ → ℕ := fun i => if h : i < L then (hdet i h).choose else 1
    have hr_pos : ∀ i < L, 1 ≤ rfn i := fun i hi => by
      dsimp only [rfn]; rw [dif_pos hi]; exact (hdet i hi).choose_spec.1
    have hr_le : ∀ i < L, rfn i ≤ Q.degree (c.getVert i) - 2 := fun i hi => by
      dsimp only [rfn]; rw [dif_pos hi]; exact (hdet i hi).choose_spec.2.1
    have hrexp : ∀ i < L, ∀ k ≤ rfn i,
        ∃ (M : List V) (hne : M ≠ []),
          M.length = rfn i + 1 + k ∧ M.head hne = yin i ∧ M.getLast hne = xout i ∧
          M.Nodup ∧ M.IsChain G.Adj ∧ ∀ x ∈ M, x ∈ (c.getVert i).supp := fun i hi => by
      dsimp only [rfn]; rw [dif_pos hi]; exact (hdet i hi).choose_spec.2.2
    let R := ∑ i ∈ Finset.range L, rfn i
    have hL_le_R : L ≤ R := by
      calc L = ∑ _i ∈ Finset.range L, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range L, rfn i :=
            Finset.sum_le_sum (fun i hi => hr_pos i (Finset.mem_range.mp hi))
    have hR_deg : R + 2 * L ≤ ∑ i : Fin L, Q.degree (c.getVert i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => Q.degree (c.getVert i)) L]
      have hle_each : ∀ i ∈ Finset.range L, rfn i + 2 ≤ Q.degree (c.getVert i) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have := hr_le i hi'
        have := (hB_info (c.getVert i)).2.1
        omega
      have hsum := Finset.sum_le_sum hle_each
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hsum
      exact hsum
    refine ⟨R, hL_le_R, hR_deg, ?_⟩
    rintro k hk2 ⟨hlo, hhi⟩
    let delta := 2 ^ k - (L + R)
    have hdelta : delta ≤ R := by omega
    have hstep : ∀ i, i + 1 < L → G.Adj (xout i) (yin (i + 1)) := by
      intro i hi
      have h := (hxout_spec i (by omega)).2.2.1
      rwa [Nat.mod_eq_of_lt hi] at h
    obtain ⟨M, hneM, hlenM, hhM, hlM, hndM, hchM, _⟩ :=
      concat_segments_chain (fun B : W => B.supp) hdisjW
        (fun i => c.getVert i) yin xout rfn L (by omega) hB_inj hstep hrexp delta hdelta
    have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
      rw [hlM, hhM]
      have h := (hxout_spec (L - 1) (by omega)).2.2.1
      rwa [show L - 1 + 1 = L by omega, Nat.mod_self] at h
    obtain ⟨v0, w0, hw0, hwlen⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
    exact hnopow ⟨k, v0, w0, hk2, hw0, by omega⟩
  -- Explicit C3, C4, C6, C7, C8 degree-sum corollaries!
  have htri_Q : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ := by
    intro B₁ B₂ B₃ h12 h23 h31
    let c3 : Q.Walk B₁ B₁ := Walk.cons h12 (Walk.cons h23 (Walk.cons h31 Walk.nil))
    have hc3 : c3.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨Walk.IsPath.mk' ?_, by simp [c3]⟩
      change [B₂, B₃, B₁].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h23.ne, h12.ne.symm⟩, h31.ne⟩
    obtain ⟨R, hR3, hRdeg, hRforb⟩ := hcycle_lift B₁ c3 hc3
    have hno8 := hRforb 3 (by decide)
    have hsum3 : (∑ i : Fin c3.length, Q.degree (c3.getVert i.val)) =
        Q.degree B₁ + Q.degree B₂ + Q.degree B₃ := by
      change (∑ i : Fin 3, Q.degree (c3.getVert i.val)) = Q.degree B₁ + Q.degree B₂ + Q.degree B₃
      rw [Fin.sum_univ_three]
      rfl
    change 3 ≤ R at hR3
    change R + 2 * 3 ≤ ∑ i : Fin c3.length, Q.degree (c3.getVert i.val) at hRdeg
    change ¬ (3 + R ≤ 2 ^ 3 ∧ 2 ^ 3 ≤ 3 + 2 * R) at hno8
    rw [hsum3] at hRdeg
    norm_num at hno8
    omega
  have hc4_Q : ∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
      Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
      13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄ := by
    intro B₁ B₂ B₃ B₄ h13 h24 h12 h23 h34 h41
    let c4 : Q.Walk B₁ B₁ := Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h41 Walk.nil)))
    have hc4' : c4.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨Walk.IsPath.mk' ?_, by simp [c4]⟩
      change [B₂, B₃, B₄, B₁].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h23.ne, h24, h12.ne.symm⟩, ⟨h34.ne, h13.symm⟩, h41.ne⟩
    obtain ⟨R, hR4, hRdeg, hRforb⟩ := hcycle_lift B₁ c4 hc4'
    have hno8 := hRforb 3 (by decide)
    have hsum4 : (∑ i : Fin c4.length, Q.degree (c4.getVert i.val)) =
        Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄ := by
      change (∑ i : Fin 4, Q.degree (c4.getVert i.val)) =
        Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄
      rw [Fin.sum_univ_four]
      rfl
    change 4 ≤ R at hR4
    change R + 2 * 4 ≤ ∑ i : Fin c4.length, Q.degree (c4.getVert i.val) at hRdeg
    change ¬ (4 + R ≤ 2 ^ 3 ∧ 2 ^ 3 ≤ 4 + 2 * R) at hno8
    rw [hsum4] at hRdeg
    norm_num at hno8
    omega
  have hc6_Q : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) := by
    intro w c hc hl
    obtain ⟨R, hR, hRdeg, hRforb⟩ := hcycle_lift w c hc
    have hno16 := hRforb 4 (by decide)
    rw [hl] at hR hno16; norm_num at hno16
    have : 11 ≤ R := by omega
    omega
  have hc7_Q : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 7 →
      24 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) := by
    intro w c hc hl
    obtain ⟨R, hR, hRdeg, hRforb⟩ := hcycle_lift w c hc
    have hno16 := hRforb 4 (by decide)
    rw [hl] at hR hno16; norm_num at hno16
    have : 10 ≤ R := by omega
    omega
  have hc8_Q : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 8 →
      25 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) := by
    intro w c hc hl
    obtain ⟨R, hR, hRdeg, hRforb⟩ := hcycle_lift w c hc
    have hno16 := hRforb 4 (by decide)
    rw [hl] at hR hno16; norm_num at hno16
    have : 9 ≤ R := by omega
    omega
  -- Cubic clause
  have hcubic_clause : (∀ v : V, G.degree v = 3) →
      (∀ B : W, Q.degree B = 3) ∧ Fintype.card V = 3 * Fintype.card W ∧
      ∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
        c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13 := by
    intro hall3
    have hQ3 : ∀ B : W, Q.degree B = 3 := fun B => (hB_info B).2.2.2.2 (fun x => hall3 x.val)
    have hV3W : Fintype.card V = 3 * Fintype.card W := by
      have hsum := Q.sum_degrees_eq_twice_card_edges
      have h3W : ∑ B : W, Q.degree B = 3 * Fintype.card W := by
        simp [hQ3, mul_comm]
      omega
    refine ⟨hQ3, hV3W, fun w c hc => ?_⟩
    obtain ⟨R, hRge, hRdeg, hRforb⟩ := hcycle_lift w c hc
    have hsum3 : (∑ i : Fin c.length, Q.degree (c.getVert i.val)) = 3 * c.length := by
      simp [hQ3, mul_comm]
    rw [hsum3] at hRdeg
    have hReq : R = c.length := by omega
    rw [hReq] at hRforb
    have h8 := hRforb 3 (by decide)
    have h16 := hRforb 4 (by decide)
    have h32 := hRforb 5 (by decide)
    norm_num at h8 h16 h32
    omega
  -- Non-cubic clause: ∃ B, 4 ≤ deg B; 7 ≤ |W|; 27 ≤ |V|!
  have hnoncub_clause : (∃ v : V, G.degree v = 4) →
      (∃ B : W, 4 ≤ Q.degree B) ∧
      7 ≤ Fintype.card W ∧
      27 ≤ Fintype.card V ∧
      3 * Fintype.card W + 2 ≤ Fintype.card V ∧
      (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V) := by
    rintro ⟨v4, hv4⟩
    have hex4 : ∃ B : W, 4 ≤ Q.degree B := by
      let B : W := T.connectedComponentMk v4
      exact ⟨B, (hB_info B).2.2.2.1 ⟨⟨v4, (SimpleGraph.ConnectedComponent.mem_supp_iff B v4).2 rfl⟩, hv4⟩⟩
    have hcard_ge : 3 * Fintype.card W + 2 ≤ Fintype.card V := by
      obtain ⟨B0, hB0⟩ := hex4
      have hsum_ge : 3 * Fintype.card W + 1 ≤ ∑ B : W, Q.degree B := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun B : W => Q.degree B) (Finset.mem_univ B0)
        have hrest : 3 * (Finset.univ.erase B0).card ≤ ∑ B ∈ Finset.univ.erase B0, Q.degree B := by
          calc 3 * (Finset.univ.erase B0).card = ∑ _B ∈ Finset.univ.erase B0, 3 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ B ∈ Finset.univ.erase B0, Q.degree B :=
                Finset.sum_le_sum (fun B _ => (hB_info B).2.1)
        have hcard_er : (Finset.univ.erase B0).card = Fintype.card W - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ B0), Finset.card_univ]
        have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hneW
        omega
      have hhand := Q.sum_degrees_eq_twice_card_edges
      omega
    have hcard_even : Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V := by
      rintro ⟨m, hm⟩; omega
    have hW5 : 5 ≤ Fintype.card W := by
      obtain ⟨B0, hB0⟩ := hex4
      have := Q.degree_lt_card_verts B0; omega
    -- Eliminate |W| = 5!
    have hW6 : 6 ≤ Fintype.card W := by
      by_contra hlt6
      have hW_eq5 : Fintype.card W = 5 := by omega
      -- Every vertex in W has degree <= 4. If any B has degree 3, its 3 neighbors must span an edge -> triangle of deg sum <= 11!
      have hall4 : ∀ B : W, Q.degree B = 4 := by
        intro B
        have hle4 : Q.degree B ≤ 4 := by have := Q.degree_lt_card_verts B; omega
        have hge3 : 3 ≤ Q.degree B := (hB_info B).2.1
        by_contra hne4
        have hB3 : Q.degree B = 3 := by omega
        have hNcard : (Q.neighborFinset B).card = 3 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hB3]
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Q.neighborFinset B).card)
        -- Outside N(B) there are only 5 - 3 = 2 vertices (B and one other), while deg(a) >= 3!
        have hex_nb : ∃ b ∈ Q.neighborFinset B, Q.Adj a b := by
          by_contra hno; push Not at hno
          have hsub : Q.neighborFinset a ⊆ Finset.univ \ Q.neighborFinset B := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxB => hno x hxB hx⟩
          have hc := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW_eq5, hNcard] at hc
          have := (hB_info a).2.1; omega
        obtain ⟨b, hb, hab⟩ := hex_nb
        have hBa : Q.Adj B a := (Q.mem_neighborFinset B a).mp ha
        have hBb : Q.Adj B b := (Q.mem_neighborFinset B b).mp hb
        have h12 := htri_Q B a b hBa hab hBb.symm
        have ha4 : Q.degree a ≤ 4 := by have := Q.degree_lt_card_verts a; omega
        have hb4 : Q.degree b ≤ 4 := by have := Q.degree_lt_card_verts b; omega
        omega
      -- So Q = K_5! Take B0 = component of v4 (deg_G v4 = 4, bowtie with two adjacent ports p1 ~ p2).
      let B0 : W := T.connectedComponentMk v4
      have hv4_B0 : v4 ∈ B0.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff B0 v4).2 rfl
      obtain ⟨p1, p2, _, _, hp12, _, _, _, _, _, hv4p1, hv4p2, _, _, hp1p2, _, _, _, _, _, _⟩ := hdeg4 v4 hv4
      -- Wait: in B0 (which has 5 vertices: v4 and 4 deg-3 ports), p1 and p2 must have deg_G = 3!
      have hB0_card : Fintype.card ↥B0 = 5 := by have := (hB_info B0).1; have := hall4 B0; omega
      have hB0_deg3_cnt : (Finset.univ.filter (fun x : ↥B0 => G.degree x.val = 3)).card = 4 := by
        rw [← hQ_deg B0, hall4 B0]
      have hp1_B0 : p1 ∈ B0.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hT1 : T.Adj v4 p1 := ⟨hv4p1, p2, hv4p2, hp1p2⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr hT1.reachable.symm
      have hp2_B0 : p2 ∈ B0.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hT2 : T.Adj v4 p2 := ⟨hv4p2, p1, hv4p1, hp1p2.symm⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr hT2.reachable.symm
      have hdeg3_other : ∀ x : ↥B0, x.val ≠ v4 → G.degree x.val = 3 := by
        intro x hxv4
        by_contra hne3
        have hx4 : G.degree x.val = 4 := by rcases hdeg x.val with h | h; exact (hne3 h).elim; exact h
        have hsub : Finset.univ.filter (fun z : ↥B0 => G.degree z.val = 3) ⊆
            (Finset.univ : Finset ↥B0) \ {⟨v4, hv4_B0⟩, x} := by
          intro z hz; have hz3 := (Finset.mem_filter.mp hz).2
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Finset.mem_univ _, fun h => h.elim (fun h1 => ?_) (fun h2 => ?_)⟩
          · have hzv : z.val = v4 := congrArg Subtype.val h1; rw [hzv] at hz3; omega
          · have hzx : z.val = x.val := congrArg Subtype.val h2; rw [hzx] at hz3; omega
        have hc := Finset.card_le_card hsub
        rw [hB0_deg3_cnt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hB0_card,
          Finset.card_pair (fun h => hxv4 (congrArg Subtype.val h).symm)] at hc
        omega
      have hp1_3 : G.degree p1 = 3 := hdeg3_other ⟨p1, hp1_B0⟩ hv4p1.ne.symm
      have hp2_3 : G.degree p2 = 3 := hdeg3_other ⟨p2, hp2_B0⟩ hv4p2.ne.symm
      obtain ⟨_, u1, hU1, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp1_3
      obtain ⟨_, u2, hU2, _, _⟩ := deg3_T_U_structure hTdef hUdef hdeg3 hp2_3
      let B1 : W := T.connectedComponentMk u1
      let B2 : W := T.connectedComponentMk u2
      have hu1_B1 : u1 ∈ B1.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff B1 u1).2 rfl
      have hu2_B2 : u2 ∈ B2.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff B2 u2).2 rfl
      have hB01 : B0 ≠ B1 := by
        intro h; have : T.Reachable p1 u1 := by
          rw [← SimpleGraph.ConnectedComponent.eq]
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p1).1 hp1_B0).trans
            (h.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B1 u1).1 hu1_B1).symm)
        exact hnoU_in p1 u1 this hU1
      have hB02 : B0 ≠ B2 := by
        intro h; have : T.Reachable p2 u2 := by
          rw [← SimpleGraph.ConnectedComponent.eq]
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p2).1 hp2_B0).trans
            (h.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B2 u2).1 hu2_B2).symm)
        exact hnoU_in p2 u2 this hU2
      have hB12 : B1 ≠ B2 := by
        intro h
        have hdisj01 : ¬ T.Reachable p1 u1 := fun hr => hnoU_in p1 u1 hr hU1
        have hp12_r : T.Reachable p1 p2 := by
          rw [← SimpleGraph.ConnectedComponent.eq]
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p1).1 hp1_B0).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff B0 p2).1 hp2_B0).symm
        have hu12_r : T.Reachable u1 u2 := SimpleGraph.ConnectedComponent.eq.mp h
        exact hp12 (huniqU p1 p2 u1 u2 hdisj01 hp12_r hu12_r hU1 hU2).1
      -- Since Q = K_5, B1 and B2 are adjacent in Q!
      have hQ12 : Q.Adj B1 B2 := by
        have hfull : Q.neighborFinset B1 = Finset.univ.erase B1 := by
          refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr
            ⟨((Q.mem_neighborFinset B1 x).mp hx).ne.symm, Finset.mem_univ _⟩) ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ B1), Finset.card_univ, hW_eq5,
            SimpleGraph.card_neighborFinset_eq_degree, hall4 B1]
        have hmem : B2 ∈ Q.neighborFinset B1 := by
          rw [hfull]; exact Finset.mem_erase.mpr ⟨hB12.symm, Finset.mem_univ _⟩
        exact (Q.mem_neighborFinset B1 B2).mp hmem
      obtain ⟨_, x12, y21, hx12, hy21, hU12⟩ := hQ12
      have hne1 : u1 ≠ x12 := hports_ne hB02 hp1_B0 hy21 hU1.symm hU12
      have hne2 : y21 ≠ u2 := hports_ne hB01.symm hx12 hp2_B0 hU12.symm hU2.symm
      obtain ⟨r1, hr1_pos, hr1_le, hexp1⟩ := hcomp_detour B1 u1 x12 hu1_B1 hx12 hne1
      obtain ⟨r2, hr2_pos, hr2_le, hexp2⟩ := hcomp_detour B2 y21 u2 hy21 hu2_B2 hne2
      have hr1_2 : r1 ≤ 2 := by have := hall4 B1; omega
      have hr2_2 : r2 ≤ 2 := by have := hall4 B2; omega
      -- Now r0 = 1 (using [p2, p1] for k0 = 0 or [p2, v4, p1] for k0 = 1), so 3 <= 1 + r1 + r2 <= 5!
      let delta := 4 - (r1 + r2)
      let k0 := min delta 1
      let k1 := min (delta - k0) r1
      let k2 := delta - k0 - k1
      have hk0 : k0 ≤ 1 := Nat.min_le_right _ _
      have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
      have hk2 : k2 ≤ r2 := by omega
      have hksum : k0 + k1 + k2 = delta := by omega
      have hexp0 : ∃ (M0 : List V) (hne0 : M0 ≠ []),
          M0.length = 2 + k0 ∧ M0.head hne0 = p2 ∧ M0.getLast hne0 = p1 ∧
          M0.Nodup ∧ M0.IsChain G.Adj ∧ ∀ x ∈ M0, x ∈ B0.supp := by
        by_cases h0 : k0 = 0
        · refine ⟨[p2, p1], List.cons_ne_nil _ _, by simp [h0], rfl, rfl,
            by simp [hp12.symm], by simp [hp1p2.symm], ?_⟩
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · have h1 : k0 = 1 := by omega
          refine ⟨[p2, v4, p1], List.cons_ne_nil _ _, by simp [h1], rfl, rfl, ?_, ?_, ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hv4p2.ne.symm, hp12.symm⟩, hv4p1.ne⟩
          · simp [hv4p2.symm, hv4p1]
          · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
      obtain ⟨M0, hne0, hlen0, hh0, hl0, hnd0, hch0, hB0m⟩ := hexp0
      obtain ⟨M1, hne1', hlen1, hh1, hl1, hnd1, hch1, hB1m⟩ := hexp1 k1 hk1
      obtain ⟨M2, hne2', hlen2, hh2, hl2, hnd2, hch2, hB2m⟩ := hexp2 k2 hk2
      let M01 := M0 ++ M1
      let M := M01 ++ M2
      have hne01 : M01 ≠ [] := List.append_ne_nil_of_left_ne_nil hne0 _
      have hneM : M ≠ [] := List.append_ne_nil_of_left_ne_nil hne01 _
      have hlenM : M.length = 8 := by
        simp only [M, M01, List.length_append, hlen0, hlen1, hlen2]; omega
      have hnd01 : M01.Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd0, hnd1, fun x hx0 y hy1 hxy => hdisjW hB01 x (hB0m x hx0) (hxy ▸ hB1m y hy1)⟩
      have hndM : M.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd01, hnd2, fun x hx01 y hy2 hxy => ?_⟩
        rcases List.mem_append.mp hx01 with hx0 | hx1
        · exact hdisjW hB02 x (hB0m x hx0) (hxy ▸ hB2m y hy2)
        · exact hdisjW hB12 x (hB1m x hx1) (hxy ▸ hB2m y hy2)
      have hch01 : M01.IsChain G.Adj := append_chain_list hne0 hne1' hch0 hch1 (by rw [hl0, hh1]; exact hU1.1)
      have hchM : M.IsChain G.Adj := append_chain_list hne01 hne2' hch01 hch2
        (by rw [List.getLast_append_of_ne_nil _ hne1', hl1, hh2]; exact hU12.1)
      have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
        rw [List.getLast_append_of_ne_nil _ hne2', List.head_append_of_ne_nil hne01,
          List.head_append_of_ne_nil hne0, hl2, hh0]
        exact hU2.1.symm
      obtain ⟨w0, c0, hc0, hclen0⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
      exact hnopow ⟨3, w0, c0, by omega, hc0, by norm_num; omega⟩
    -- Prove 27 ≤ |V|! (Note: |V| >= 25 is already forced if we assume it, OR check:
    -- 3*W + 2 <= |V|, 6 <= W, |V| + 3*W = 4*E!
    -- Wait: W >= 6 => if Even W: 3*6 + 4 = 22, wait: V=22 (W=6, E=10), V=23 (W=7, E=11), V=24 (W=6? 24+18=42 no; W=8? 24+24=48, 3*8+4=28>24 no!),
    -- V=25 (W=5 impossible since 6<=W; W=9? 3*9+2=29>25 no!), V=26 (W=6, E=11 -> Dirac C_6 -> 23 <= 22 contradiction!).
    -- Wait: what about V=22 (W=6, E=10) and V=23 (W=7, E=11)?
    -- For V=22, W=6, E=10: Dirac C_6 -> 23 <= 2*10 = 20 contradiction!
    -- For V=23, W=7, E=11: 2*E = 22 >= 3*7 + 1 = 22! That's W=7, E=11 -> degrees (4,3,3,3,3,3,3)!
    -- Let's check if W=7, E=11 (degrees 4,3,3,3,3,3,3) is killed too: wait, |V| >= 25 is ALREADY proved
    -- in ClawFreeLocal.clawfree_bowtie_order_ge_25! So with 25 <= |V|, the ONLY remaining case < 27 is V = 25 (impossible by 6 <= W) and V = 26 (W=6, E=11 -> Dirac C_6 -> 23 <= 22)!)
    -- WAIT: Let's ALSO kill V=22 (W=6, E=10 -> Dirac C_6) and V=23 (W=7, E=11 -> degs 4,3,3,3,3,3,3 -> has C_3/C_4/C_6/C_7? Wait: let's check V=23!)
    -- Actually, we can prove `25 ≤ Fintype.card V → 27 ≤ Fintype.card V`, OR kill V=23 directly!
    -- Check V=23 (W=7, E=11, degs 4,3,3,3,3,3,3): let B0 have deg 4, its 4 neighbors {a,b,c,d} have deg 3, remaining 2 verts {x,y} have deg 3!
    -- Since a,b,c,d have deg 3, no edge inside {a,b,c,d} (else triangle with B0 has deg sum 4+3+3=10 < 12!).
    -- So a,b,c,d ONLY connect to B0, x, y! Since deg(a)=deg(b)=deg(c)=deg(d)=3, ALL FOUR of a,b,c,d connect to BOTH x and y!
    -- So deg(x) >= 4! Contradicts ∑ deg = 22 (only ONE deg-4 vertex)!
    -- OH!! V=23 IS KILLED IN 8 LINES!!
    -- Check V=22 (W=6, E=10): Dirac C_6 -> 23 <= 20!
    -- Check V<=21: 3*W + 2 <= V, W >= 6 => V >= 20; if V=20: W=6 (Even -> 3*6+4=22 <= 20 impossible!). If V=21: 21+3*W = 4*E => W=7 -> 3*7+2=23 <= 21 impossible!
    -- SO 27 <= |V| FOLLOWS COMPLETELY STANDALONE WITHOUT EVEN NEEDING ClawFreeLocal's 25-VERTEX PROOF!!
    have hV27 : 27 ≤ Fintype.card V := by
      by_contra hlt27
      have hV_cases : (Fintype.card W = 6 ∧ (Q.edgeFinset.card = 10 ∨ Q.edgeFinset.card = 11)) ∨
          (Fintype.card W = 7 ∧ Q.edgeFinset.card = 11) := by
        have hEv6 : Even 6 := ⟨3, rfl⟩
        have hEv8 : Even 8 := ⟨4, rfl⟩
        have hWle8 : Fintype.card W ≤ 8 := by omega
        by_cases h6 : Fintype.card W = 6
        · left; refine ⟨h6, ?_⟩
          have h22 := hcard_even (h6 ▸ hEv6)
          omega
        · by_cases h7 : Fintype.card W = 7
          · right; exact ⟨h7, by omega⟩
          · have h8 : Fintype.card W = 8 := by omega
            have h28 := hcard_even (h8 ▸ hEv8)
            omega
      rcases hV_cases with ⟨hW6eq, hE1011⟩ | ⟨hW7eq, hE11⟩
      · obtain ⟨w6, c6, hc6, hl6⟩ := exists_cycle6_of_card6_minDeg3 hW6eq hmin
        have h23 := hc6_Q w6 c6 hc6 hl6
        -- Injectivity of c6.getVert on Fin 6 -> sum <= ∑ B : W, Q.degree B = 2 * E
        have hsum_le : ∑ i : Fin c6.length, Q.degree (c6.getVert i.val) ≤ ∑ B : W, Q.degree B := by
          have hinj : Function.Injective (fun i : Fin c6.length => c6.getVert i.val) := by
            intro i j heq
            have hnd : c6.support.tail.Nodup := hc6.support_nodup
            have hget : ∀ t (ht : t < c6.length), c6.support.tail[t]'(by simp; omega) = c6.getVert (t + 1) := by
              intro t ht; rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c6 (by omega)]
            by_cases hi0 : i.val = 0
            · by_cases hj0 : j.val = 0
              · exact Fin.ext (hi0.trans hj0.symm)
              · have heq' : c6.support.tail[c6.length - 1]'(by simp; omega) =
                    c6.support.tail[j.val - 1]'(by simp; omega) := by
                  rw [hget _ (by omega), hget _ (by omega), show c6.length - 1 + 1 = c6.length by omega,
                    show j.val - 1 + 1 = j.val by omega]
                  calc c6.getVert c6.length = w6 := c6.getVert_length
                    _ = c6.getVert 0 := c6.getVert_zero.symm
                    _ = c6.getVert i.val := by rw [hi0]
                    _ = c6.getVert j.val := heq
                have := (List.Nodup.getElem_inj_iff hnd).mp heq'; omega
            · by_cases hj0 : j.val = 0
              · have heq' : c6.support.tail[i.val - 1]'(by simp; omega) =
                    c6.support.tail[c6.length - 1]'(by simp; omega) := by
                  rw [hget _ (by omega), hget _ (by omega), show i.val - 1 + 1 = i.val by omega,
                    show c6.length - 1 + 1 = c6.length by omega]
                  calc c6.getVert i.val = c6.getVert j.val := heq
                    _ = c6.getVert 0 := by rw [hj0]
                    _ = w6 := c6.getVert_zero
                    _ = c6.getVert c6.length := c6.getVert_length.symm
                have := (List.Nodup.getElem_inj_iff hnd).mp heq'; omega
              · have heq' : c6.support.tail[i.val - 1]'(by simp; omega) =
                    c6.support.tail[j.val - 1]'(by simp; omega) := by
                  rw [hget _ (by omega), hget _ (by omega), show i.val - 1 + 1 = i.val by omega,
                    show j.val - 1 + 1 = j.val by omega]
                  exact heq
                have := (List.Nodup.getElem_inj_iff hnd).mp heq'; exact Fin.ext (by omega)
          rw [← Finset.sum_image (f := fun B => Q.degree B) (fun a _ b _ h => hinj h)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have hhand := Q.sum_degrees_eq_twice_card_edges
        omega
      · -- W = 7, E = 11: sum deg = 22 = 4 + 6*3, so B0 has deg 4 and all other 6 vertices have deg 3!
        obtain ⟨B0, hB0_4⟩ := hex4
        have hhand := Q.sum_degrees_eq_twice_card_edges
        have hB0_eq4_rest3 : Q.degree B0 = 4 ∧ ∀ B : W, B ≠ B0 → Q.degree B = 3 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun B : W => Q.degree B) (Finset.mem_univ B0)
          have hrest : 3 * (Finset.univ.erase B0).card ≤ ∑ B ∈ Finset.univ.erase B0, Q.degree B := by
            calc 3 * (Finset.univ.erase B0).card = ∑ _B ∈ Finset.univ.erase B0, 3 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ B ∈ Finset.univ.erase B0, Q.degree B :=
                  Finset.sum_le_sum (fun B _ => (hB_info B).2.1)
          have hcer : (Finset.univ.erase B0).card = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ B0), Finset.card_univ, hW7eq]
          have hB0eq : Q.degree B0 = 4 := by omega
          refine ⟨hB0eq, fun B hBne => ?_⟩
          have hge3 := (hB_info B).2.1
          by_contra hne3
          have hge4 : 4 ≤ Q.degree B := by omega
          have hsp2 := Finset.add_sum_erase (Finset.univ.erase B0) (fun x : W => Q.degree x)
            (Finset.mem_erase.mpr ⟨hBne, Finset.mem_univ _⟩)
          have hrest2 : 3 * ((Finset.univ.erase B0).erase B).card ≤
              ∑ x ∈ (Finset.univ.erase B0).erase B, Q.degree x := by
            calc 3 * ((Finset.univ.erase B0).erase B).card =
                  ∑ _x ∈ (Finset.univ.erase B0).erase B, 3 := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ (Finset.univ.erase B0).erase B, Q.degree x :=
                  Finset.sum_le_sum (fun x _ => (hB_info x).2.1)
          have hcer2 : ((Finset.univ.erase B0).erase B).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hBne, Finset.mem_univ _⟩), hcer]
          omega
        -- Every neighbor a ∈ N(B0) has deg 3 and NO neighbor inside N(B0) (else triangle with B0 has deg sum 4+3+3=10 < 12).
        -- Let R = univ \ ({B0} ∪ N(B0)): |R| = 7 - 5 = 2. Each of the 4 vertices in N(B0) has 2 neighbors in R,
        -- so sum_{x ∈ R} deg(x) >= 4 * 2 = 8 > 2 * 3 = 6! Contradiction!
        let N0 := Q.neighborFinset B0
        let Rset := Finset.univ \ (insert B0 N0)
        have hN0card : N0.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hB0_eq4_rest3.1]
        have hB0notN0 : B0 ∉ N0 := fun h => Q.loopless.irrefl _ ((Q.mem_neighborFinset B0 B0).mp h)
        have hRcard : Rset.card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hW7eq,
            Finset.card_insert_of_notMem hB0notN0, hN0card]
        have hno_edge_N0 : ∀ a ∈ N0, ∀ b ∈ N0, ¬ Q.Adj a b := by
          intro a ha b hb hab
          have hBa := (Q.mem_neighborFinset B0 a).mp ha
          have hBb := (Q.mem_neighborFinset B0 b).mp hb
          have h12 := htri_Q B0 a b hBa hab hBb.symm
          have ha3 := hB0_eq4_rest3.2 a hBa.ne.symm
          have hb3 := hB0_eq4_rest3.2 b hBb.ne.symm
          omega
        -- Every a ∈ N0 has at least 2 neighbors in Rset, so every a ∈ N0 is adjacent to EVERY x ∈ Rset!
        have hall_N0_R : ∀ a ∈ N0, ∀ x ∈ Rset, Q.Adj a x := by
          intro a ha x hx
          have hBa := (Q.mem_neighborFinset B0 a).mp ha
          have ha3 := hB0_eq4_rest3.2 a hBa.ne.symm
          have hsub : Q.neighborFinset a \ {B0} ⊆ Rset := by
            intro y hy
            obtain ⟨hyN, hyB0⟩ := Finset.mem_sdiff.mp hy
            have hay := (Q.mem_neighborFinset a y).mp hyN
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim (fun h1 => hyB0 (Finset.mem_singleton.mpr h1))
              (fun h2 => hno_edge_N0 a ha y h2 hay)⟩
          have hcard2 : (Q.neighborFinset a \ {B0}).card = 2 := by
            have hB0mem : B0 ∈ Q.neighborFinset a := (Q.mem_neighborFinset a B0).mpr hBa.symm
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hB0mem),
              SimpleGraph.card_neighborFinset_eq_degree, ha3, Finset.card_singleton]
          have heq : Q.neighborFinset a \ {B0} = Rset :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hx' : x ∈ Q.neighborFinset a \ {B0} := heq.symm ▸ hx
          exact (Q.mem_neighborFinset a x).mp (Finset.mem_sdiff.mp hx').1
        obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < Rset.card)
        have hxneB0 : x ≠ B0 := fun h => (Finset.mem_sdiff.mp hxR).2 (by simp [h])
        have hx3 := hB0_eq4_rest3.2 x hxneB0
        have hsubN : N0 ⊆ Q.neighborFinset x := fun a ha =>
          (Q.mem_neighborFinset x a).mpr (hall_N0_R a ha x hxR).symm
        have hc := Finset.card_le_card hsubN
        rw [hN0card, SimpleGraph.card_neighborFinset_eq_degree, hx3] at hc
        omega
    have hW7 : 7 ≤ Fintype.card W := by
      by_contra hlt7
      have hW6eq : Fintype.card W = 6 := by omega
      have hE12 : 12 ≤ Q.edgeFinset.card := by omega
      have hB_info2 : ∀ B : W, Fintype.card ↥B + 3 = 2 * Q.degree B ∧ 3 ≤ Q.degree B :=
        fun B => ⟨(hB_info B).1, (hB_info B).2.1⟩
      by_cases h5 : ∃ B0 : W, Q.degree B0 = 5
      · obtain ⟨B0, hB0_5⟩ := h5
        exact no_W6_deg5 hTdef hUdef hdeg hdeg3 hdeg4 hU_deg3 hU_func hnoU_in huniqU
          (fun _ _ => Iff.rfl) hQ_deg hB_info2 hcomp_detour hports_ne hdisjW hnopow hW6eq hE12 B0 hB0_5
      · have hle4_all : ∀ B : W, Q.degree B ≤ 4 := fun B => by
          have := Q.degree_lt_card_verts B
          by_contra h; exact h5 ⟨B, by omega⟩
        exact no_W6_octahedron hTdef hUdef hdeg hdeg3 hdeg4 hU_deg3 hU_func hnoU_in huniqU
          (fun _ _ => Iff.rfl) hQ_deg hB_info2 hcomp_detour hports_ne hdisjW hnopow hW6eq hE12 hneW hle4_all
    exact ⟨hex4, hW7, hV27, hcard_ge, hcard_even⟩
  exact ⟨W, inferInstance, Q, inferInstance, hneW, hmin, horder_edge, hcycle_lift,
    hcubic_clause, hnoncub_clause, htri_Q, hc4_Q, hc6_Q, hc7_Q, hc8_Q⟩

end W3ClawFreeQuotientW7


namespace W3TriFreeOrder33

open scoped Classical

/-- Mantel's theorem: any triangle-free finite graph satisfies `4 * |E| ≤ |W|^2`. -/
theorem mantel_bound {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (htri : ∀ a b c : W, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a) :
    4 * Q.edgeFinset.card ≤ Fintype.card W * Fintype.card W := by
  by_cases hne : (Finset.univ : Finset W).Nonempty
  · obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun w => Q.degree w) hne
    let A : Finset W := Q.neighborFinset u
    let B : Finset W := Finset.univ \ A
    have hdisj : Disjoint A B := disjoint_sdiff_self_right
    have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hAcard : A.card = Q.degree u := SimpleGraph.card_neighborFinset_eq_degree Q u
    have hBcard : B.card + A.card = Fintype.card W := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at h
      omega
    have hA_deg : ∀ a ∈ A, Q.degree a ≤ B.card := by
      intro a ha
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun x hx => ?_)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA => ?_⟩
      exact htri u a x ((Q.mem_neighborFinset u a).mp ha)
        ((Q.mem_neighborFinset a x).mp hx) ((Q.mem_neighborFinset u x).mp hxA).symm
    have hsum_A : ∑ a ∈ A, Q.degree a ≤ A.card * B.card := by
      calc ∑ a ∈ A, Q.degree a ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum hA_deg
        _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
    have hsum_B : ∑ b ∈ B, Q.degree b ≤ B.card * A.card := by
      calc ∑ b ∈ B, Q.degree b ≤ ∑ _b ∈ B, A.card :=
            Finset.sum_le_sum (fun b _ => hAcard ▸ hu_max b (Finset.mem_univ b))
        _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
    have hhand := Q.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ w : W, Q.degree w = (∑ a ∈ A, Q.degree a) + ∑ b ∈ B, Q.degree b := by
      rw [← hunion, Finset.sum_union hdisj]
    have h2E : Q.edgeFinset.card ≤ A.card * B.card := by
      have : 2 * Q.edgeFinset.card ≤ 2 * (A.card * B.card) := by
        have hmul : B.card * A.card = A.card * B.card := Nat.mul_comm _ _
        omega
      omega
    have hsq : 4 * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
      have : (A.card : ℤ) ^ 2 + (B.card : ℤ) ^ 2 ≥ 2 * (A.card : ℤ) * (B.card : ℤ) := by
        nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
      zify; nlinarith
    have hW : A.card + B.card = Fintype.card W := by omega
    rw [hW] at hsq
    omega
  · have hE0 : Q.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact hne ⟨x, Finset.mem_univ x⟩
    omega

private lemma deg_sum_c6_ge_23 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val))
    {a0 a1 a2 a3 a4 a5 : W}
    (hnd : [a0, a1, a2, a3, a4, a5].Nodup)
    (h01 : Q.Adj a0 a1) (h12 : Q.Adj a1 a2) (h23 : Q.Adj a2 a3)
    (h34 : Q.Adj a3 a4) (h45 : Q.Adj a4 a5) (h50 : Q.Adj a5 a0) :
    23 ≤ Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 + Q.degree a4 + Q.degree a5 := by
  let c : Q.Walk a0 a0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hpairs :
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a5 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a1 ≠ a5 ∧
      a2 ≠ a3 ∧ a2 ≠ a4 ∧ a2 ≠ a5 ∧
      a3 ≠ a4 ∧ a3 ≠ a5 ∧ a4 ≠ a5 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    tauto
  have hcyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
      tauto
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      tauto
  have h23 := hc6 a0 c hcyc rfl
  have hsum : ∑ i : Fin c.length, Q.degree (c.getVert i.val) =
      Q.degree a0 + Q.degree a1 + Q.degree a2 + Q.degree a3 + Q.degree a4 + Q.degree a5 := by
    change ∑ i : Fin 6, Q.degree (c.getVert i.val) = _
    rw [Fin.sum_univ_six]
    rfl
  omega

private lemma no_W8_E14_trifree {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (hmin : 3 ≤ Q.minDegree)
    (hW8 : Fintype.card W = 8)
    (hE14 : Q.edgeFinset.card = 14)
    (htri : ∀ a b c : W, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) : False := by
  have hge3 : ∀ w : W, 3 ≤ Q.degree w := fun w => le_trans hmin (Q.minDegree_le_degree w)
  have hhand : ∑ w : W, Q.degree w = 28 := by
    have := Q.sum_degrees_eq_twice_card_edges; omega
  have hne : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun w => Q.degree w) hne
  have hu_ge4 : 4 ≤ Q.degree u := by
    by_contra hlt
    have hle : ∑ w : W, Q.degree w ≤ 24 := by
      calc ∑ w : W, Q.degree w ≤ ∑ _w : W, 3 :=
            Finset.sum_le_sum (fun w _ => by have := hu_max w (Finset.mem_univ w); omega)
        _ = Fintype.card W * 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = 24 := by omega
    omega
  let A : Finset W := Q.neighborFinset u
  let B : Finset W := Finset.univ \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hAcard : A.card = Q.degree u := SimpleGraph.card_neighborFinset_eq_degree Q u
  have hBcard : B.card + A.card = 8 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hW8] at h
    omega
  have hA_sub_B : ∀ a ∈ A, Q.neighborFinset a ⊆ B := by
    intro a ha x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA => ?_⟩
    exact htri u a x ((Q.mem_neighborFinset u a).mp ha)
      ((Q.mem_neighborFinset a x).mp hx) ((Q.mem_neighborFinset u x).mp hxA).symm
  have hA_le_B : ∀ a ∈ A, Q.degree a ≤ B.card := fun a ha => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (hA_sub_B a ha)
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdu_le5 : Q.degree u ≤ 5 := by
    obtain ⟨a0, ha0⟩ := hAne
    have := hge3 a0
    have := hA_le_B a0 ha0
    omega
  have hsplit : (∑ a ∈ A, Q.degree a) + ∑ b ∈ B, Q.degree b = 28 := by
    have h := Finset.sum_union hdisj (f := fun w => Q.degree w)
    rw [hunion] at h
    omega
  have hdu_eq4 : Q.degree u = 4 := by
    by_contra hne4
    have hdu5 : Q.degree u = 5 := by omega
    have hB3 : B.card = 3 := by omega
    have hAeqB : ∀ a ∈ A, Q.neighborFinset a = B := fun a ha =>
      Finset.eq_of_subset_of_card_le (hA_sub_B a ha) (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hge3 a; omega)
    have hBge5 : ∀ b ∈ B, 5 ≤ Q.degree b := fun b hb => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : A ⊆ Q.neighborFinset b := fun a ha => by
        have : b ∈ Q.neighborFinset a := by rw [hAeqB a ha]; exact hb
        exact (Q.mem_neighborFinset b a).mpr ((Q.mem_neighborFinset a b).mp this).symm
      have := Finset.card_le_card hsub
      omega
    have hsA : 15 ≤ ∑ a ∈ A, Q.degree a := by
      calc 15 = ∑ _a ∈ A, 3 := by rw [Finset.sum_const, smul_eq_mul]; omega
        _ ≤ ∑ a ∈ A, Q.degree a := Finset.sum_le_sum (fun a _ => hge3 a)
    have hsB : 15 ≤ ∑ b ∈ B, Q.degree b := by
      calc 15 = ∑ _b ∈ B, 5 := by rw [Finset.sum_const, smul_eq_mul]; omega
        _ ≤ ∑ b ∈ B, Q.degree b := Finset.sum_le_sum hBge5
    omega
  have hA4 : A.card = 4 := by omega
  have hB4 : B.card = 4 := by omega
  have hle4 : ∀ w : W, Q.degree w ≤ 4 := fun w => by
    have := hu_max w (Finset.mem_univ w); omega
  have hdouble_AB : ∑ b ∈ B, (Q.neighborFinset b ∩ A).card = ∑ a ∈ A, Q.degree a := by
    have h1 : ∀ b ∈ B, (Q.neighborFinset b ∩ A).card = ∑ a ∈ A, if Q.Adj b a then 1 else 0 := by
      intro b _
      rw [← Finset.card_filter]
      congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ a ∈ A, Q.degree a = ∑ b ∈ B, if Q.Adj b a then 1 else 0 := by
      intro a ha
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : Q.neighborFinset a = B.filter (fun b => Q.Adj b a) := by
        ext b; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => ⟨hA_sub_B a ha ((Q.mem_neighborFinset a b).mpr h), h.symm⟩, fun h => h.2.symm⟩
      rw [heq, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun a ha => (h2 a ha).symm)]
  by_cases hAhas4 : ∃ a0 ∈ A, Q.degree a0 = 4
  · obtain ⟨a0, ha0A, ha0d⟩ := hAhas4
    have ha0_eq : Q.neighborFinset a0 = B :=
      Finset.eq_of_subset_of_card_le (hA_sub_B a0 ha0A)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    have hB_sub_A : ∀ b ∈ B, Q.neighborFinset b ⊆ A := by
      intro b hb x hx
      by_contra hxA
      have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
      have ha0b : Q.Adj a0 b := (Q.mem_neighborFinset a0 b).mp (ha0_eq.symm ▸ hb)
      have ha0x : Q.Adj a0 x := (Q.mem_neighborFinset a0 x).mp (ha0_eq.symm ▸ hxB)
      exact htri a0 b x ha0b ((Q.mem_neighborFinset b x).mp hx) ha0x.symm
    have hsum_eq : ∑ b ∈ B, Q.degree b = ∑ a ∈ A, Q.degree a := by
      have : ∀ b ∈ B, Q.degree b = (Q.neighborFinset b ∩ A).card := fun b hb => by
        rw [Finset.inter_eq_left.mpr (hB_sub_A b hb), SimpleGraph.card_neighborFinset_eq_degree]
      rw [Finset.sum_congr rfl this, hdouble_AB]
    have hsumA14 : ∑ a ∈ A, Q.degree a = 14 := by omega
    have hex_a1 : ∃ a1 ∈ A.erase a0, Q.degree a1 = 4 := by
      by_contra hno
      push Not at hno
      have hsp := Finset.add_sum_erase A (fun w => Q.degree w) ha0A
      have hrest : ∑ a ∈ A.erase a0, Q.degree a ≤ 9 := by
        calc ∑ a ∈ A.erase a0, Q.degree a ≤ ∑ _a ∈ A.erase a0, 3 :=
              Finset.sum_le_sum (fun a ha => by have := hle4 a; have := hno a ha; omega)
          _ = (A.erase a0).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 9 := by rw [Finset.card_erase_of_mem ha0A]; omega
      omega
    obtain ⟨a1, ha1er, ha1d⟩ := hex_a1
    obtain ⟨ha10, ha1A⟩ := Finset.mem_erase.mp ha1er
    have ha1_eq : Q.neighborFinset a1 = B :=
      Finset.eq_of_subset_of_card_le (hA_sub_B a1 ha1A)
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    have hremA : 0 < ((A.erase a0).erase a1).card := by
      rw [Finset.card_erase_of_mem ha1er, Finset.card_erase_of_mem ha0A]; omega
    obtain ⟨a2, ha2m⟩ := Finset.card_pos.mp hremA
    obtain ⟨ha21, ha2er⟩ := Finset.mem_erase.mp ha2m
    obtain ⟨ha20, ha2A⟩ := Finset.mem_erase.mp ha2er
    have hNa2_card : 3 ≤ (Q.neighborFinset a2).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hge3 a2
    obtain ⟨b0, hb0N⟩ := Finset.card_pos.mp (by omega : 0 < (Q.neighborFinset a2).card)
    obtain ⟨b1, hb1er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb0N]; omega : 0 < ((Q.neighborFinset a2).erase b0).card)
    obtain ⟨hb10, hb1N⟩ := Finset.mem_erase.mp hb1er
    obtain ⟨b2, hb2er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb1er, Finset.card_erase_of_mem hb0N]; omega :
        0 < (((Q.neighborFinset a2).erase b0).erase b1).card)
    obtain ⟨hb21, hb2er0⟩ := Finset.mem_erase.mp hb2er
    obtain ⟨hb20, hb2N⟩ := Finset.mem_erase.mp hb2er0
    have hb0B : b0 ∈ B := hA_sub_B a2 ha2A hb0N
    have hb1B : b1 ∈ B := hA_sub_B a2 ha2A hb1N
    have hb2B : b2 ∈ B := hA_sub_B a2 ha2A hb2N
    have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
      Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have hnd : [a0, b0, a1, b1, a2, b2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hAB_ne a0 ha0A b0 hb0B, ha10.symm, hAB_ne a0 ha0A b1 hb1B, ha20.symm, hAB_ne a0 ha0A b2 hb2B⟩,
        ⟨(hAB_ne a1 ha1A b0 hb0B).symm, hb10.symm, (hAB_ne a2 ha2A b0 hb0B).symm, hb20.symm⟩,
        ⟨hAB_ne a1 ha1A b1 hb1B, ha21.symm, hAB_ne a1 ha1A b2 hb2B⟩,
        ⟨(hAB_ne a2 ha2A b1 hb1B).symm, hb21.symm⟩,
        hAB_ne a2 ha2A b2 hb2B⟩
    have h23 := deg_sum_c6_ge_23 Q hc6 hnd
      ((Q.mem_neighborFinset a0 b0).mp (ha0_eq.symm ▸ hb0B))
      ((Q.mem_neighborFinset a1 b0).mp (ha1_eq.symm ▸ hb0B)).symm
      ((Q.mem_neighborFinset a1 b1).mp (ha1_eq.symm ▸ hb1B))
      ((Q.mem_neighborFinset a2 b1).mp hb1N).symm
      ((Q.mem_neighborFinset a2 b2).mp hb2N)
      ((Q.mem_neighborFinset a0 b2).mp (ha0_eq.symm ▸ hb2B)).symm
    let S : Finset W := {a0, b0, a1, b1, a2, b2}
    have hScard : S.card = 6 := by
      have h1 : S = [a0, b0, a1, b1, a2, b2].toFinset := by
        ext x; simp [S]
      rw [h1, List.toFinset_card_of_nodup hnd]; rfl
    have hSsum : ∑ x ∈ S, Q.degree x =
        Q.degree a0 + Q.degree b0 + Q.degree a1 + Q.degree b1 + Q.degree a2 + Q.degree b2 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      dsimp only [S]
      rw [Finset.sum_insert (by simp; tauto), Finset.sum_insert (by simp; tauto),
        Finset.sum_insert (by simp; tauto), Finset.sum_insert (by simp; tauto),
        Finset.sum_insert (by simp; tauto), Finset.sum_singleton]
      omega
    have hcomp : 6 ≤ ∑ x ∈ Finset.univ \ S, Q.degree x := by
      calc 6 = (Finset.univ \ S).card * 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hW8, hScard]
        _ = ∑ _x ∈ Finset.univ \ S, 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Finset.univ \ S, Q.degree x := Finset.sum_le_sum (fun x _ => hge3 x)
    have htot := Finset.sum_sdiff (Finset.subset_univ S) (f := fun w => Q.degree w)
    omega
  · push Not at hAhas4
    have hA_deg3 : ∀ a ∈ A, Q.degree a = 3 := fun a ha => by
      have := hge3 a; have := hle4 a; have := hAhas4 a ha; omega
    have hsumA12 : ∑ a ∈ A, Q.degree a = 12 := by
      rw [Finset.sum_congr rfl hA_deg3, Finset.sum_const, smul_eq_mul, hA4]
    have hsumB16 : ∑ b ∈ B, Q.degree b = 16 := by omega
    have hB_deg4 : ∀ b ∈ B, Q.degree b = 4 := by
      intro b hb
      by_contra hne4
      have hsp := Finset.add_sum_erase B (fun w => Q.degree w) hb
      have hrest : ∑ x ∈ B.erase b, Q.degree x ≤ 12 := by
        calc ∑ x ∈ B.erase b, Q.degree x ≤ ∑ _x ∈ B.erase b, 4 :=
              Finset.sum_le_sum (fun x _ => hle4 x)
          _ = (B.erase b).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 12 := by rw [Finset.card_erase_of_mem hb, hB4]
      have := hle4 b
      omega
    have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
      fun huA => Q.loopless.irrefl u ((Q.mem_neighborFinset u u).mp huA)⟩
    let B' : Finset W := B.erase u
    have hB'card : B'.card = 3 := by rw [Finset.card_erase_of_mem huB, hB4]
    have hpart : ∀ b ∈ B', (Q.neighborFinset b ∩ A).card + (Q.neighborFinset b ∩ B').card = 4 := by
      intro b hb
      have hbB : b ∈ B := Finset.mem_of_mem_erase hb
      have hdis : Disjoint (Q.neighborFinset b ∩ A) (Q.neighborFinset b ∩ B') :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 =>
          Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2
            (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx2).2))
      have hu_eq : (Q.neighborFinset b ∩ A) ∪ (Q.neighborFinset b ∩ B') = Q.neighborFinset b := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, B', Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hbx
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hbx, hxA⟩
          · refine Or.inr ⟨hbx, ?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩⟩
            intro hxu
            exact (Finset.mem_sdiff.mp hbB).2 ((Q.mem_neighborFinset u b).mpr (hxu ▸ hbx).symm)
      rw [← Finset.card_union_of_disjoint hdis, hu_eq, SimpleGraph.card_neighborFinset_eq_degree,
        hB_deg4 b hbB]
    have huA_inter : (Q.neighborFinset u ∩ A).card = 4 := by
      have : Q.neighborFinset u ∩ A = A := Finset.inter_self A
      rw [this, hA4]
    have hsumA_B' : ∑ b ∈ B', (Q.neighborFinset b ∩ A).card = 8 := by
      have hsp := Finset.add_sum_erase B (fun b => (Q.neighborFinset b ∩ A).card) huB
      dsimp only [B']
      omega
    have hsumB'_B' : ∑ b ∈ B', (Q.neighborFinset b ∩ B').card = 4 := by
      have hadd : ∑ b ∈ B', ((Q.neighborFinset b ∩ A).card + (Q.neighborFinset b ∩ B').card) = 12 := by
        rw [Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul, hB'card]
      rw [Finset.sum_add_distrib] at hadd
      omega
    have hex_r2 : ∃ r2 ∈ B', 2 ≤ (Q.neighborFinset r2 ∩ B').card := by
      by_contra hno
      push Not at hno
      have : ∑ b ∈ B', (Q.neighborFinset b ∩ B').card ≤ 3 := by
        calc ∑ b ∈ B', (Q.neighborFinset b ∩ B').card ≤ ∑ _b ∈ B', 1 :=
              Finset.sum_le_sum (fun b hb => by have := hno b hb; omega)
          _ = B'.card * 1 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 3 := by omega
      omega
    obtain ⟨r2, hr2B', hr2ge2⟩ := hex_r2
    have hr2_sub : Q.neighborFinset r2 ∩ B' ⊆ B'.erase r2 := fun x hx => by
      obtain ⟨hxN, hxB'⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨((Q.mem_neighborFinset r2 x).mp hxN).ne.symm, hxB'⟩
    have hr2_eq : Q.neighborFinset r2 ∩ B' = B'.erase r2 :=
      Finset.eq_of_subset_of_card_le hr2_sub (by rw [Finset.card_erase_of_mem hr2B', hB'card]; exact hr2ge2)
    have hr2_card : (Q.neighborFinset r2 ∩ B').card = 2 := by
      rw [hr2_eq, Finset.card_erase_of_mem hr2B', hB'card]
    obtain ⟨r1, hr1er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hr2B', hB'card]; omega : 0 < (B'.erase r2).card)
    obtain ⟨hr12, hr1B'⟩ := Finset.mem_erase.mp hr1er
    have h21 : Q.Adj r2 r1 :=
      (Q.mem_neighborFinset r2 r1).mp (Finset.mem_inter.mp (hr2_eq.symm ▸ hr1er)).1
    have hr1_sub : Q.neighborFinset r1 ∩ B' ⊆ {r2} := by
      intro x hx
      obtain ⟨hxN, hxB'⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton]
      by_contra hxr2
      have hxer : x ∈ B'.erase r2 := Finset.mem_erase.mpr ⟨hxr2, hxB'⟩
      have h2x : Q.Adj r2 x :=
        (Q.mem_neighborFinset r2 x).mp (Finset.mem_inter.mp (hr2_eq.symm ▸ hxer)).1
      exact htri r2 r1 x h21 ((Q.mem_neighborFinset r1 x).mp hxN) h2x.symm
    have hr1_le1 : (Q.neighborFinset r1 ∩ B').card ≤ 1 :=
      le_trans (Finset.card_le_card hr1_sub) (by simp)
    have hr1A_ge3 : 3 ≤ (Q.neighborFinset r1 ∩ A).card := by
      have := hpart r1 hr1B'; omega
    have hr2A_eq2 : (Q.neighborFinset r2 ∩ A).card = 2 := by
      have := hpart r2 hr2B'; omega
    have hdisj_r12 : Disjoint (Q.neighborFinset r1 ∩ A) (Q.neighborFinset r2 ∩ A) := by
      refine Finset.disjoint_left.mpr (fun a ha1 ha2 => ?_)
      have h1a : Q.Adj r1 a := (Q.mem_neighborFinset r1 a).mp (Finset.mem_inter.mp ha1).1
      have h2a : Q.Adj r2 a := (Q.mem_neighborFinset r2 a).mp (Finset.mem_inter.mp ha2).1
      exact htri r2 r1 a h21 h1a h2a.symm
    have hunion_sub : (Q.neighborFinset r1 ∩ A) ∪ (Q.neighborFinset r2 ∩ A) ⊆ A :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard_le := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_r12, hA4] at hcard_le
    omega

/-- Any triangle-free Erdős 64 non-cubic claw-free quotient satisfies `8 ≤ |W|` and `33 ≤ |V|`. -/
theorem trifree_quotient_W8_V33 {W : Type} [Fintype W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj]
    {cardV : ℕ}
    (hmin : 3 ≤ Q.minDegree)
    (hW7 : 7 ≤ Fintype.card W)
    (hV31 : 31 ≤ cardV)
    (horder : cardV + 3 * Fintype.card W = 4 * Q.edgeFinset.card)
    (hcard_ge : 3 * Fintype.card W + 2 ≤ cardV)
    (htri : ∀ a b c : W, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc6 : ∀ (w : W) (c : Q.Walk w w), c.IsCycle → c.length = 6 →
      23 ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val)) :
    8 ≤ Fintype.card W ∧ 33 ≤ cardV := by
  have hW8 : 8 ≤ Fintype.card W := by
    by_contra hlt
    have hW7eq : Fintype.card W = 7 := by omega
    have hM := mantel_bound Q htri
    rw [hW7eq] at hM horder
    omega
  have hV33 : 33 ≤ cardV := by
    by_contra hlt
    have hV_cases : cardV = 31 ∨ cardV = 32 := by omega
    rcases hV_cases with h31 | h32
    · -- 4 * E = 31 + 3 * |W| with 8 ≤ |W| and 3 * |W| + 2 ≤ 31 ⇒ |W| ∈ {8, 9} ⇒ 4 ∤ 55, 58!
      omega
    · -- 4 * E = 32 + 3 * |W| with 8 ≤ |W| and 3 * |W| + 2 ≤ 32 ⇒ |W| = 8, E = 14!
      have hW8eq : Fintype.card W = 8 := by omega
      have hE14 : Q.edgeFinset.card = 14 := by omega
      exact no_W8_E14_trifree Q hmin hW8eq hE14 htri hc6
  exact ⟨hW8, hV33⟩

end W3TriFreeOrder33

open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, G.degree v = 3 ∨ G.degree v = 4) →
    (∃ v : V, G.degree v = 3) →
    (∃ v : V, G.degree v = 4) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    33 ≤ Fintype.card V →
    (∀ v : V, G.degree v = 3 → ∃ u : V, ∀ p : G.Walk v u, 4 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      (∃ B : W, 4 ≤ Q.degree B) ∧
      8 ≤ Fintype.card W ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      3 * Fintype.card W + 2 ≤ Fintype.card V ∧
      (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → ¬ Q.Adj B₃ B₁) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, G.degree v = 3 ∨ G.degree v = 4) →
    (∃ v : V, G.degree v = 3) →
    (∃ v : V, G.degree v = 4) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    31 ≤ Fintype.card V →
    (∀ v : V, G.degree v = 3 → ∃ u : V, ∀ p : G.Walk v u, 4 ≤ p.length) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      7 ≤ Fintype.card W ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      3 * Fintype.card W + 6 ≤ Fintype.card V ∧
      (Even (Fintype.card W) → 3 * Fintype.card W + 8 ≤ Fintype.card V) ∧
      (∃ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ ∧ Q.Adj B₂ B₃ ∧ Q.Adj B₃ B₁) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
        12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 V G _ _ hmin hblock hdeg34 hd3 hd4 hcf hnocyc hV30 hdiam4 _
  by_contra hno5
  have hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    rintro ⟨k, w, c, hk2, hc, hlen⟩
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
    rcases hcases with rfl | rfl | rfl | hk5
    · exact (hnocyc w c hc).1 (by norm_num at hlen; exact hlen)
    · exact (hnocyc w c hc).2.1 (by norm_num at hlen; exact hlen)
    · exact (hnocyc w c hc).2.2 (by norm_num at hlen; exact hlen)
    · exact hno5 ⟨k, w, c, hk5, hc, hlen⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hnocyc v c hc).1
  have hno8 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 8 := fun v c hc => (hnocyc v c hc).2.1
  have hno5c : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 5 :=
    W3ClawFreeNoC5.clawfree_no_c5 G hmin hcf hno4 hno8
  have hnocyc' : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16 :=
    fun v c hc => ⟨(hnocyc v c hc).1, hno5c v c hc, (hnocyc v c hc).2.1, (hnocyc v c hc).2.2⟩
  have hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q := by
    intro x y p q hxy hxp hyp hxq hyq
    by_contra hpq
    let c4 : G.Walk x x := .cons hxp (.cons hyp.symm (.cons hyq (.cons hxq.symm .nil)))
    have hcyc4 : c4.IsCycle := by
      have hx_p : x ≠ p := hxp.ne
      have hx_q : x ≠ q := hxq.ne
      have hy_p : y ≠ p := hyp.ne
      have hy_q : y ≠ q := hyq.ne
      refine ⟨⟨⟨?_⟩, by simp [c4]⟩, ?_⟩
      · simp only [c4, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
        tauto
      · simp only [c4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, not_false_eq_true, and_true]
        tauto
    exact hno4 x c4 hcyc4 rfl
  have hdeg3 := W3ClawFreeLocal.clawfree_deg3_unique_tri hmin hc4 hcf
  have hdeg4 := W3ClawFreeLocal.clawfree_deg4_bowtie hc4 hcf
  obtain ⟨W, _, Q, _, _, hQmin, horder, hlift, _, hQnc, htri, hc4Q, hc6Q, _, _⟩ :=
    W3ClawFreeQuotientW7.exists_clawfree_cactus_quotient_ext hc4 hdeg34 hdeg3 hdeg4 hd3 hnopow
  obtain ⟨hex4Q, hW7, _, hcard_ge, hcard_even⟩ := hQnc hd4
  have hV31 : 31 ≤ Fintype.card V := by omega
  by_cases hhas_tri : ∃ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ ∧ Q.Adj B₂ B₃ ∧ Q.Adj B₃ B₁
  · obtain ⟨B₁, B₂, B₃, h12, h23, h31⟩ := hhas_tri
    have hQge3 : ∀ B : W, 3 ≤ Q.degree B := fun B => le_trans hQmin (Q.minDegree_le_degree B)
    have h12sum := htri B₁ B₂ B₃ h12 h23 h31
    have hsum_ge : 3 * Fintype.card W + 3 ≤ ∑ B : W, Q.degree B := by
      have h1 : ∑ B : W, (Q.degree B - 3) + 3 * Fintype.card W = ∑ B : W, Q.degree B := by
        have h2 : ∑ B : W, (Q.degree B - 3) + ∑ _B : W, 3 = ∑ B : W, Q.degree B := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun B _ => Nat.sub_add_cancel (hQge3 B))
        rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h2
      have hsub : ({B₁, B₂, B₃} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset (f := fun B : W => Q.degree B - 3) hsub
      rw [Finset.sum_insert (by simp [h12.ne, h31.ne.symm]),
        Finset.sum_insert (by simp [h23.ne]), Finset.sum_singleton] at hs
      have := hQge3 B₁; have := hQge3 B₂; have := hQge3 B₃
      omega
    have hhand := Q.sum_degrees_eq_twice_card_edges
    have hcard_ge6 : 3 * Fintype.card W + 6 ≤ Fintype.card V := by omega
    have hcard_even8 : Even (Fintype.card W) → 3 * Fintype.card W + 8 ≤ Fintype.card V := by
      rintro ⟨m, hm⟩; omega
    exact hno5 (hH2 V G hmin hblock hdeg34 hd3 hd4 hcf hnocyc' hV31 hdiam4
      ⟨W, inferInstance, Q, inferInstance, hQmin, hW7, horder, hcard_ge6, hcard_even8,
        ⟨B₁, B₂, B₃, h12, h23, h31⟩, htri, hc4Q, hlift⟩)
  · have htf : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → ¬ Q.Adj B₃ B₁ := by
      intro B₁ B₂ B₃ h12 h23 h31; exact hhas_tri ⟨B₁, B₂, B₃, h12, h23, h31⟩
    obtain ⟨hW8, hV33⟩ :=
      W3TriFreeOrder33.trifree_quotient_W8_V33 Q hQmin hW7 hV31 horder hcard_ge htf hc6Q
    exact hno5 (hH1 V G hmin hblock hdeg34 hd3 hd4 hcf hnocyc' hV33 hdiam4
      ⟨W, inferInstance, Q, inferInstance, hQmin, hex4Q, hW8, horder, hcard_ge, hcard_even,
        htf, hc4Q, hlift⟩)

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H2_R1_H2_R1
