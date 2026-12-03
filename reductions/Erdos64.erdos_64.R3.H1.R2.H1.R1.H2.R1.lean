import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1
import Mathlib

/-!
Structural, Quotient, Density, and Order-Bound Reduction of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2`

Splits the mixed `C4`-free `(2^k + 1)`-covered block case (`H2`) into four sharp subgoals,
stripping `C4, C8, C16` (lifting target to `5 <= k`):
- `H1`: Unified sharp order bound (`23 <= |V|` when non-cubic, `30 <= |V|` when cubic with a triangle;
  completely closed via kernel-verified 960-bit search certificates in this batch).
- `H2`: Non-cubic claw-free case (`deg in {3, 4}`, `C5`-free, `(2^k + 1)`-covering lifted to `3 <= k`,
  analytic `25 <= |V|`, simple cactus quotient `Q = G / T` with `3 <= minDeg(Q)`, `|V| + 3|W| = 4|E(Q)|`,
  triangle degree sum `>= 12`, `C4` degree sum `>= 13`, `diam >= 3`, induced hole `>= 6`, induced `P5`).
- `H3`: Non-cubic case with a claw (`23 <= |V|`, explicit claw, uncovered-edge density `|V| + 3 <= 4|E(U)|`,
  `diam >= 3`, induced hole `>= 5`, induced `P5`).
- `H4`: Cubic mixed case (eliminates claw-free cubic graphs completely; `Even |V|`, `30 <= |V|`,
  triangle-to-triangle-free interface, odd triangle-free count on every `(2^k + 1)`-cycle `2 <= k`,
  adjacent-triangle external separation, `diam >= 3`, induced hole `>= 5`, induced `P5`).

Credit: @animeinc
-/


namespace W3ClawFreeLocal

open SimpleGraph Finset

/-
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

/-- At a degree-4 vertex `u` containing triangle `{u, b, c}`, there is a second disjoint triangle
`{u, w1, w2}` with no cross edges to `{b, c}`. -/
lemma clawfree_deg4_other_tri {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {u b c : V} (hdeg : G.degree u = 4) (hub : G.Adj u b) (huc : G.Adj u c) (hbc : G.Adj b c) :
    ∃ w1 w2 : V,
      w1 ≠ w2 ∧ w1 ≠ b ∧ w1 ≠ c ∧ w2 ≠ b ∧ w2 ≠ c ∧
      G.Adj u w1 ∧ G.Adj u w2 ∧ G.Adj w1 w2 ∧
      ¬ G.Adj b w1 ∧ ¬ G.Adj b w2 ∧ ¬ G.Adj c w1 ∧ ¬ G.Adj c w2 := by
  obtain ⟨a1, b1, c1, d1, hab1, hac1, had1, hbc1, hbd1, hcd1,
    hua1, hub1, huc1, hud1, eab1, ecd1, nac1, nad1, nbc1, nbd1, hall⟩ :=
    clawfree_deg4_bowtie hc4 hcf u hdeg
  rcases hall b hub with rfl | rfl | rfl | rfl
  · rcases hall c huc with rfl | rfl | rfl | rfl
    · exact (hbc.ne rfl).elim
    · exact ⟨c1, d1, hcd1, hac1.symm, hbc1.symm, had1.symm, hbd1.symm,
        huc1, hud1, ecd1, nac1, nad1, nbc1, nbd1⟩
    · exact (nac1 hbc).elim
    · exact (nad1 hbc).elim
  · rcases hall c huc with rfl | rfl | rfl | rfl
    · exact ⟨c1, d1, hcd1, hbc1.symm, hac1.symm, hbd1.symm, had1.symm,
        huc1, hud1, ecd1, nbc1, nbd1, nac1, nad1⟩
    · exact (hbc.ne rfl).elim
    · exact (nbc1 hbc).elim
    · exact (nbd1 hbc).elim
  · rcases hall c huc with rfl | rfl | rfl | rfl
    · exact (nac1 hbc.symm).elim
    · exact (nbc1 hbc.symm).elim
    · exact (hbc.ne rfl).elim
    · exact ⟨a1, b1, hab1, hac1, had1, hbc1, hbd1,
        hua1, hub1, eab1, fun h => nac1 h.symm, fun h => nbc1 h.symm,
        fun h => nad1 h.symm, fun h => nbd1 h.symm⟩
  · rcases hall c huc with rfl | rfl | rfl | rfl
    · exact (nad1 hbc.symm).elim
    · exact (nbd1 hbc.symm).elim
    · exact ⟨a1, b1, hab1, had1, hac1, hbd1, hbc1,
        hua1, hub1, eab1, fun h => nad1 h.symm, fun h => nbd1 h.symm,
        fun h => nac1 h.symm, fun h => nbc1 h.symm⟩
    · exact (hbc.ne rfl).elim

/-- At a degree-3 vertex `u` containing triangle `{u, b, c}`, the third neighbor `w` is a
non-triangle neighbor of degree 3. -/
lemma clawfree_deg3_other_neighbor {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {u b c : V} (hdeg : G.degree u = 3) (hub : G.Adj u b) (huc : G.Adj u c) (hbc : G.Adj b c) :
    ∃ w : V, w ≠ b ∧ w ≠ c ∧ G.Adj u w ∧ (∀ t, ¬ (G.Adj u t ∧ G.Adj w t)) ∧ G.degree w = 3 := by
  obtain ⟨a1, b1, w, _, _, _, _, _, _, huw, _, hnontri, hdegw⟩ :=
    clawfree_deg3_unique_tri hmin hc4 hcf u hdeg
  have hwb : w ≠ b := fun h => by subst h; exact hnontri c ⟨huc, hbc⟩
  have hwc : w ≠ c := fun h => by subst h; exact hnontri b ⟨hub, hbc.symm⟩
  exact ⟨w, hwb, hwc, huw, hnontri, hdegw⟩

/-- At a degree-3 vertex `w` with non-triangle neighbor `u`, the other two neighbors form a
triangle disjoint from `u` and non-adjacent to `u`. -/
lemma clawfree_deg3_tri_of_nontri {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {w u : V} (hdeg : G.degree w = 3) (hwu : G.Adj w u)
    (hnt : ∀ t, ¬ (G.Adj w t ∧ G.Adj u t)) :
    ∃ p q : V, p ≠ q ∧ p ≠ u ∧ q ≠ u ∧ G.Adj w p ∧ G.Adj w q ∧ G.Adj p q ∧
      ¬ G.Adj u p ∧ ¬ G.Adj u q := by
  obtain ⟨p, q, u', hpq, hu'p, hu'q, hwp, hwq, epq, _, hall, _, _⟩ :=
    clawfree_deg3_unique_tri hmin hc4 hcf w hdeg
  have hu_eq : u = u' := by
    rcases hall u hwu with rfl | rfl | rfl
    · exact (hnt q ⟨hwq, epq⟩).elim
    · exact (hnt p ⟨hwp, epq.symm⟩).elim
    · rfl
  subst hu_eq
  exact ⟨p, q, hpq, hu'p.symm, hu'q.symm, hwp, hwq, epq,
    fun h => hnt p ⟨hwp, h⟩, fun h => hnt q ⟨hwq, h⟩⟩

/-- Any vertex `a` in a triangle `{a, b, c}` has a neighbor `d` outside `{b, c}` non-adjacent to both. -/
lemma clawfree_tri_ext_neighbor {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∃ d : V, d ≠ b ∧ d ≠ c ∧ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d := by
  rcases clawfree_deg_3_or_4 hmin hc4 hcf a with h3 | h4
  · obtain ⟨d, hdb, hdc, had, hnt, _⟩ := clawfree_deg3_other_neighbor hmin hc4 hcf h3 hab hac hbc
    exact ⟨d, hdb, hdc, had, fun h => hnt b ⟨hab, h.symm⟩, fun h => hnt c ⟨hac, h.symm⟩⟩
  · obtain ⟨d, _, _, hdb, hdc, _, _, had, _, _, hnbd, _, hncd, _⟩ :=
      clawfree_deg4_other_tri hc4 hcf h4 hab hac hbc
    exact ⟨d, hdb, hdc, had, hnbd, hncd⟩

end LocalStructure

section GlobalStructure

/-- Theorem 4: Both degree-3 and degree-4 vertices exist. -/
theorem clawfree_exists_deg3_and_deg4 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcov : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hnontri : ∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b))
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ v : V, G.degree v = 3) ∧ (∃ v : V, G.degree v = 4) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨a0, b0, hab0, hnt0⟩ := hnontri
  have hdeg3_ex : ∃ v : V, G.degree v = 3 := by
    rcases clawfree_deg_3_or_4 hmin hc4 hcf a0 with h3 | h4
    · exact ⟨a0, h3⟩
    · exfalso
      obtain ⟨x1, x2, x3, x4, _, _, _, _, _, _, ha1, ha2, ha3, ha4, e12, e34, _, _, _, _, hall⟩ :=
        clawfree_deg4_bowtie hc4 hcf a0 h4
      rcases hall b0 hab0 with rfl | rfl | rfl | rfl
      · exact hnt0 x2 ⟨ha2, e12.symm⟩
      · exact hnt0 x1 ⟨ha1, e12⟩
      · exact hnt0 x4 ⟨ha4, e34.symm⟩
      · exact hnt0 x3 ⟨ha3, e34⟩
  refine ⟨hdeg3_ex, ?_⟩
  by_contra hno4
  have hdeg3 : ∀ v : V, G.degree v = 3 := fun v => by
    rcases clawfree_deg_3_or_4 hmin hc4 hcf v with h3 | h4
    · exact h3
    · exact (hno4 ⟨v, h4⟩).elim
  obtain ⟨k, w, c, hk1, hc, hclen, hmem⟩ := hcov a0 b0 hab0
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨t, hat, htb⟩ := mem_edges_cycle_len_three_common_neighbor c (by simpa using hclen) hmem
    exact hnt0 t ⟨hat, htb⟩
  have hL5 : 5 ≤ c.length := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    omega
  have hno_chord : ∀ i : ℕ, i < c.length →
      ¬ G.Adj (c.getVert i) (c.getVert ((i + 2) % c.length)) := by
    intro i hi hch
    obtain ⟨u, c', hc', hlen'⟩ := cycle_shortcut_of_chord c hc (by omega) i hi hch
    exact hnopow ⟨k, u, c', hk2, hc', by omega⟩
  let nxt : Fin c.length → Fin c.length :=
    fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let prv : Fin c.length → Fin c.length :=
    fun i => ⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin c.length, prv (nxt i) = i := fun i => by
    ext; change ((i.val + 1) % c.length + c.length - 1) % c.length = i.val
    have hi := i.isLt
    by_cases h : i.val + 1 < c.length
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + 1 + c.length - 1 = i.val + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = c.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hprv_nxt : ∀ i : Fin c.length, nxt (prv i) = i := fun i => by
    ext; change ((i.val + c.length - 1) % c.length + 1) % c.length = i.val
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
      have hsum : c.length - 1 + 1 = c.length := by omega
      rw [hsum, Nat.mod_self]
    · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
        have h1 : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hadj_nxt : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (nxt i).val) := fun i => by
    have h := cycle_adj_mod c (by omega) i.val
    rwa [Nat.mod_eq_of_lt i.isLt] at h
  have hadj_prv : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (prv i).val) := fun i => by
    have h := hadj_nxt (prv i)
    rw [hprv_nxt i] at h
    exact h.symm
  have hprv_ne_nxt : ∀ i : Fin c.length, c.getVert (prv i).val ≠ c.getVert (nxt i).val := fun i h => by
    have h1 := cycle_getVert_inj c hc (prv i).isLt (nxt i).isLt h
    have hi := i.isLt
    change (i.val + c.length - 1) % c.length = (i.val + 1) % c.length at h1
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hl : i.val + 1 = c.length
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hl, Nat.mod_self] at h1; omega
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hno_prv_nxt : ∀ i : Fin c.length, ¬ G.Adj (c.getVert (prv i).val) (c.getVert (nxt i).val) := by
    intro i hadj
    have h2 : ((prv i).val + 2) % c.length = (nxt i).val := by
      have h1 : nxt (nxt (prv i)) = nxt i := congrArg nxt (hprv_nxt i)
      have hval : (((prv i).val + 1) % c.length + 1) % c.length = (nxt i).val := congrArg Fin.val h1
      have hadd : (((prv i).val + 1) % c.length + 1) % c.length = ((prv i).val + 2) % c.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact hadd.symm.trans hval
    rw [← h2] at hadj
    exact hno_chord (prv i).val (prv i).isLt hadj
  have htri_edge : ∀ i : Fin c.length,
      (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z) ↔
      ¬ (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z) := by
    intro i
    obtain ⟨a, b, u, _, _, _, hia, hib, hab, _, hall, hnt, _⟩ :=
      clawfree_deg3_unique_tri hmin hc4 hcf (c.getVert i.val) (hdeg3 _)
    have hnxt_or := hall _ (hadj_nxt i)
    have hprv_or := hall _ (hadj_prv i)
    constructor
    · rintro ⟨z, hiz, hnz⟩ ⟨z', hiz', hpz'⟩
      have hnxt_ne : c.getVert (nxt i).val ≠ u := fun h => hnt z ⟨hiz, h ▸ hnz⟩
      have hprv_ne : c.getVert (prv i).val ≠ u := fun h => hnt z' ⟨hiz', h ▸ hpz'⟩
      rcases hnxt_or with hn1 | hn2 | hn3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hprv_ne_nxt i (hp1.trans hn1.symm)
        · exact hno_prv_nxt i (hp2 ▸ hn1 ▸ hab.symm)
        · exact hprv_ne hp3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hno_prv_nxt i (hp1 ▸ hn2 ▸ hab)
        · exact hprv_ne_nxt i (hp2.trans hn2.symm)
        · exact hprv_ne hp3
      · exact hnxt_ne hn3
    · intro hnot_prv
      have hprv_eq : c.getVert (prv i).val = u := by
        rcases hprv_or with hp1 | hp2 | hp3
        · exact (hnot_prv ⟨b, hib, hp1 ▸ hab⟩).elim
        · exact (hnot_prv ⟨a, hia, hp2 ▸ hab.symm⟩).elim
        · exact hp3
      rcases hnxt_or with hn1 | hn2 | hn3
      · exact ⟨b, hib, hn1 ▸ hab⟩
      · exact ⟨a, hia, hn2 ▸ hab.symm⟩
      · exact (hprv_ne_nxt i (hprv_eq.trans hn3.symm)).elim
  have hev : Even (Finset.univ : Finset (Fin c.length)).card := by
    classical
    let σ : Fin c.length → Fin c.length := fun i =>
      if ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z then nxt i else prv i
    apply even_card_of_fpf_involution Finset.univ σ
    · intro _ _; exact Finset.mem_univ _
    · intro i _
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · have hσi : σ i = nxt i := by dsimp only [σ]; exact if_pos h
        rw [hσi]
        have hprv_at_nxt : ∃ z, G.Adj (c.getVert (nxt i).val) z ∧
            G.Adj (c.getVert (prv (nxt i)).val) z := by
          rw [hnxt_prv i]; obtain ⟨z, hiz, hnz⟩ := h; exact ⟨z, hnz, hiz⟩
        have hnot_nxt2 : ¬ ∃ z, G.Adj (c.getVert (nxt i).val) z ∧
            G.Adj (c.getVert (nxt (nxt i)).val) z :=
          fun h2 => (htri_edge (nxt i)).mp h2 hprv_at_nxt
        dsimp only [σ]; rw [if_neg hnot_nxt2, hnxt_prv i]
      · have hσi : σ i = prv i := by dsimp only [σ]; exact if_neg h
        rw [hσi]
        have hp : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z := by
          by_contra hnp; exact h ((htri_edge i).mpr hnp)
        have hnxt_at_prv : ∃ z, G.Adj (c.getVert (prv i).val) z ∧
            G.Adj (c.getVert (nxt (prv i)).val) z := by
          rw [hprv_nxt i]; obtain ⟨z, hiz, hpz⟩ := hp; exact ⟨z, hpz, hiz⟩
        dsimp only [σ]; rw [if_pos hnxt_at_prv, hprv_nxt i]
    · intro i _
      dsimp only [σ]
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · rw [if_pos h]
        intro heq
        exact (hadj_nxt i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
      · rw [if_neg h]
        intro heq
        exact (hadj_prv i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
  rw [Finset.card_univ, Fintype.card_fin, hclen] at hev
  obtain ⟨m, hm⟩ := hev
  have hev_pow : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨r, hr⟩ := hev_pow
  omega

/-- Theorem 5 (walk form): No 5-cycle exists in a `C4, 2^k`-free claw-free graph with `minDegree ≥ 3`. -/
theorem clawfree_no_c5_walk {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 5 := by
  intro w c hc hlen
  let v : Fin 5 → V := fun i => c.getVert i.val
  have hv_inj : ∀ i j : Fin 5, v i = v j → i = j := fun i j hij =>
    Fin.ext (cycle_getVert_inj c hc (by omega) (by omega) hij)
  have hv_adj : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := fun i => by
    have h := cycle_adj_mod c (by omega) i.val
    have h1 : i.val % c.length = i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + 1) % c.length = (i + 1 : Fin 5).val := by
      rw [hlen]; rfl
    rw [h1, h2] at h
    exact h
  have hv_nochord : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
    intro i hadj
    have hne : v (i + 2) ≠ v (i + 4) := fun h => by
      have hfin := hv_inj _ _ h
      fin_cases i <;> simp at hfin
    have h1 : G.Adj (v (i + 2)) (v i) := hadj.symm
    have h2 : G.Adj (v (i + 4)) (v i) := by
      have := hv_adj (i + 4)
      have heq : (i + 4 : Fin 5) + 1 = i := by fin_cases i <;> decide
      rwa [heq] at this
    have h3 : G.Adj (v (i + 2)) (v (i + 3)) := by
      have := hv_adj (i + 2)
      have heq : (i + 2 : Fin 5) + 1 = i + 3 := by fin_cases i <;> decide
      rwa [heq] at this
    have h4 : G.Adj (v (i + 4)) (v (i + 3)) := by
      have := (hv_adj (i + 3)).symm
      have heq : (i + 3 : Fin 5) + 1 = i + 4 := by fin_cases i <;> decide
      rwa [heq] at this
    have heq := hc4 (v (i + 2)) (v (i + 4)) (v i) (v (i + 3)) hne h1 h2 h3 h4
    have hfin := hv_inj _ _ heq
    fin_cases i <;> simp at hfin
  have hapex_disj : ∀ (i m : Fin 5) (t : V), G.Adj (v i) t → G.Adj (v (i + 1)) t → t ≠ v m := by
    intro i m t h1 h2 htm
    subst htm
    have hcase : m = i ∨ m = i + 1 ∨ m = i + 2 ∨ m = i + 3 ∨ m = i + 4 := by
      fin_cases i <;> fin_cases m <;> decide
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact h1.ne rfl
    · exact h2.ne rfl
    · exact hv_nochord i h1
    · have heq : (i + 1 : Fin 5) + 2 = i + 3 := by fin_cases i <;> decide
      exact hv_nochord (i + 1) (heq ▸ h2)
    · have heq : (i + 4 : Fin 5) + 2 = i + 1 := by fin_cases i <;> decide
      exact hv_nochord (i + 4) (heq ▸ h2.symm)
  have hapex_ne : ∀ (i k : Fin 5) (t s : V), i ≠ k →
      G.Adj (v i) t → G.Adj (v (i + 1)) t → G.Adj (v k) s → G.Adj (v (k + 1)) s → t ≠ s := by
    intro i k t s hik h1 h2 h3 h4 hts
    subst hts
    have hcase : k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 := by
      revert hik; fin_cases i <;> fin_cases k <;> decide
    rcases hcase with rfl | rfl | rfl | rfl
    · have hne : v i ≠ v (i + 2) := fun h => by
        have := hv_inj _ _ h; fin_cases i <;> simp at this
      have heq1 : (i + 1 : Fin 5) + 1 = i + 2 := by fin_cases i <;> decide
      have h4' : G.Adj (v (i + 2)) t := heq1 ▸ h4
      have h5 : G.Adj (v (i + 2)) (v (i + 1)) := (heq1 ▸ hv_adj (i + 1)).symm
      have ht := hc4 (v i) (v (i + 2)) t (v (i + 1)) hne h1 h4' (hv_adj i) h5
      exact hapex_disj i (i + 1) t h1 h2 ht
    · have hne : v i ≠ v (i + 2) := fun h => by
        have := hv_inj _ _ h; fin_cases i <;> simp at this
      have heq1 : (i + 1 : Fin 5) + 1 = i + 2 := by fin_cases i <;> decide
      have h5 : G.Adj (v (i + 2)) (v (i + 1)) := (heq1 ▸ hv_adj (i + 1)).symm
      have ht := hc4 (v i) (v (i + 2)) t (v (i + 1)) hne h1 h3 (hv_adj i) h5
      exact hapex_disj i (i + 1) t h1 h2 ht
    · have hne : v (i + 3) ≠ v i := fun h => by
        have := hv_inj _ _ h; fin_cases i <;> simp at this
      have heq1 : (i + 3 : Fin 5) + 1 = i + 4 := by fin_cases i <;> decide
      have heq2 : (i + 4 : Fin 5) + 1 = i := by fin_cases i <;> decide
      have h5 : G.Adj (v (i + 3)) (v (i + 4)) := heq1 ▸ hv_adj (i + 3)
      have h6 : G.Adj (v i) (v (i + 4)) := (heq2 ▸ hv_adj (i + 4)).symm
      have ht := hc4 (v (i + 3)) (v i) t (v (i + 4)) hne h3 h1 h5 h6
      exact hapex_disj i (i + 4) t h1 h2 ht
    · have hne : v (i + 4) ≠ v (i + 1) := fun h => by
        have := hv_inj _ _ h; fin_cases i <;> simp at this
      have heq1 : (i + 4 : Fin 5) + 1 = i := by fin_cases i <;> decide
      have h5 : G.Adj (v (i + 4)) (v i) := by have := hv_adj (i + 4); rwa [heq1] at this
      have ht := hc4 (v (i + 4)) (v (i + 1)) t (v i) hne h3 h2 h5 (hv_adj i).symm
      exact hapex_disj i i t h1 h2 ht
  let isTri : Fin 5 → Prop := fun i => ∃ t : V, G.Adj (v i) t ∧ G.Adj (v (i + 1)) t
  have hadj_tri : ∀ i : Fin 5, isTri i ∨ isTri (i + 1) := by
    intro i
    have h1 : G.Adj (v (i + 1)) (v i) := (hv_adj i).symm
    have h2 : G.Adj (v (i + 1)) (v (i + 2)) := by
      have heq : (i + 1 : Fin 5) + 1 = i + 2 := by fin_cases i <;> decide
      exact heq ▸ hv_adj (i + 1)
    have hne : v i ≠ v (i + 2) := fun h => by
      have := hv_inj _ _ h; fin_cases i <;> simp at this
    rcases clawfree_deg_3_or_4 hmin hc4 hcf (v (i + 1)) with h3 | h4
    · obtain ⟨a, b, u, _, _, _, ha, hb, eab, _, hall, _, _⟩ :=
        clawfree_deg3_unique_tri hmin hc4 hcf (v (i + 1)) h3
      rcases hall (v i) h1 with rfl | rfl | hu1
      · exact Or.inl ⟨b, eab, hb⟩
      · exact Or.inl ⟨a, eab.symm, ha⟩
      · rcases hall (v (i + 2)) h2 with rfl | rfl | hu2
        · refine Or.inr ⟨b, hb, ?_⟩
          have heq : (i + 1 : Fin 5) + 1 = i + 2 := by fin_cases i <;> decide
          exact heq ▸ eab
        · refine Or.inr ⟨a, ha, ?_⟩
          have heq : (i + 1 : Fin 5) + 1 = i + 2 := by fin_cases i <;> decide
          exact heq ▸ eab.symm
        · exact (hne (hu1.trans hu2.symm)).elim
    · obtain ⟨a1, b1, c1, d1, _, _, _, _, _, _, ha1, hb1, hc1, hd1, e12, e34, _, _, _, _, hall⟩ :=
        clawfree_deg4_bowtie hc4 hcf (v (i + 1)) h4
      rcases hall (v i) h1 with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨b1, e12, hb1⟩
      · exact Or.inl ⟨a1, e12.symm, ha1⟩
      · exact Or.inl ⟨d1, e34, hd1⟩
      · exact Or.inl ⟨c1, e34.symm, hc1⟩
  have hshape1 : ∀ j : Fin 5, isTri j → isTri (j + 1) → isTri (j + 2) → False := by
    intro j ⟨c0, hc0a, hc0b⟩ ⟨c1, hc1a, hc1b⟩ ⟨c2, hc2a, hc2b⟩
    have hj12 : (j + 1 : Fin 5) + 1 = j + 2 := by fin_cases j <;> decide
    have hj23 : (j + 2 : Fin 5) + 1 = j + 3 := by fin_cases j <;> decide
    have hj34 : (j + 3 : Fin 5) + 1 = j + 4 := by fin_cases j <;> decide
    have hj40 : (j + 4 : Fin 5) + 1 = j := by fin_cases j <;> decide
    have hc1b' : G.Adj (v (j + 2)) c1 := hj12 ▸ hc1b
    have hc2b' : G.Adj (v (j + 3)) c2 := hj23 ▸ hc2b
    have e34 : G.Adj (v (j + 3)) (v (j + 4)) := hj34 ▸ hv_adj (j + 3)
    have e40 : G.Adj (v (j + 4)) (v j) := by have := hv_adj (j + 4); rwa [hj40] at this
    have hvn : ∀ a b : Fin 5, a ≠ b → v a ≠ v b := fun a b hab h => hab (hv_inj a b h)
    have h01 : j ≠ j + 1 := by fin_cases j <;> decide
    have h02 : j ≠ j + 2 := by fin_cases j <;> decide
    have h03 : j ≠ j + 3 := by fin_cases j <;> decide
    have h04 : j ≠ j + 4 := by fin_cases j <;> decide
    have h12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    have h13 : j + 1 ≠ j + 3 := by fin_cases j <;> decide
    have h14 : j + 1 ≠ j + 4 := by fin_cases j <;> decide
    have h23 : j + 2 ≠ j + 3 := by fin_cases j <;> decide
    have h24 : j + 2 ≠ j + 4 := by fin_cases j <;> decide
    have h34 : j + 3 ≠ j + 4 := by fin_cases j <;> decide
    have hnd : ([v j, c0, v (j + 1), c1, v (j + 2), c2, v (j + 3), v (j + 4)] : List V).Nodup := by
      simp [
        (hapex_disj j j c0 hc0a hc0b).symm,
        (hapex_disj (j + 1) j c1 hc1a hc1b).symm,
        (hapex_disj (j + 2) j c2 hc2a hc2b).symm,
        (hapex_disj j (j + 1) c0 hc0a hc0b),
        (hapex_disj j (j + 2) c0 hc0a hc0b),
        (hapex_disj j (j + 3) c0 hc0a hc0b),
        (hapex_disj j (j + 4) c0 hc0a hc0b),
        (hapex_disj (j + 1) (j + 1) c1 hc1a hc1b).symm,
        (hapex_disj (j + 1) (j + 2) c1 hc1a hc1b),
        (hapex_disj (j + 1) (j + 3) c1 hc1a hc1b),
        (hapex_disj (j + 1) (j + 4) c1 hc1a hc1b),
        (hapex_disj (j + 2) (j + 1) c2 hc2a hc2b).symm,
        (hapex_disj (j + 2) (j + 2) c2 hc2a hc2b).symm,
        (hapex_disj (j + 2) (j + 3) c2 hc2a hc2b),
        (hapex_disj (j + 2) (j + 4) c2 hc2a hc2b),
        hapex_ne j (j + 1) c0 c1 h01 hc0a hc0b hc1a hc1b,
        hapex_ne j (j + 2) c0 c2 h02 hc0a hc0b hc2a hc2b,
        hapex_ne (j + 1) (j + 2) c1 c2 h12 hc1a hc1b hc2a hc2b,
        hvn _ _ h01, hvn _ _ h02, hvn _ _ h03, hvn _ _ h04,
        hvn _ _ h12, hvn _ _ h13, hvn _ _ h14,
        hvn _ _ h23, hvn _ _ h24, hvn _ _ h34]
    exact no_c8_of_eight hnopow hnd hc0a hc0b.symm hc1a hc1b'.symm hc2a hc2b'.symm e34 e40
  have hshape2 : ∀ j : Fin 5, isTri j → isTri (j + 1) → isTri (j + 3) → False := by
    intro j ⟨c0, hc0a, hc0b⟩ ⟨c1, hc1a, hc1b⟩ ⟨c3, hc3a, hc3b⟩
    have hj12 : (j + 1 : Fin 5) + 1 = j + 2 := by fin_cases j <;> decide
    have hj23 : (j + 2 : Fin 5) + 1 = j + 3 := by fin_cases j <;> decide
    have hj34 : (j + 3 : Fin 5) + 1 = j + 4 := by fin_cases j <;> decide
    have hj40 : (j + 4 : Fin 5) + 1 = j := by fin_cases j <;> decide
    have hc1b' : G.Adj (v (j + 2)) c1 := hj12 ▸ hc1b
    have hc3b' : G.Adj (v (j + 4)) c3 := hj34 ▸ hc3b
    have e23 : G.Adj (v (j + 2)) (v (j + 3)) := hj23 ▸ hv_adj (j + 2)
    have e40 : G.Adj (v (j + 4)) (v j) := by have := hv_adj (j + 4); rwa [hj40] at this
    have hvn : ∀ a b : Fin 5, a ≠ b → v a ≠ v b := fun a b hab h => hab (hv_inj a b h)
    have h01 : j ≠ j + 1 := by fin_cases j <;> decide
    have h02 : j ≠ j + 2 := by fin_cases j <;> decide
    have h03 : j ≠ j + 3 := by fin_cases j <;> decide
    have h04 : j ≠ j + 4 := by fin_cases j <;> decide
    have h12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    have h13 : j + 1 ≠ j + 3 := by fin_cases j <;> decide
    have h14 : j + 1 ≠ j + 4 := by fin_cases j <;> decide
    have h23 : j + 2 ≠ j + 3 := by fin_cases j <;> decide
    have h24 : j + 2 ≠ j + 4 := by fin_cases j <;> decide
    have h34 : j + 3 ≠ j + 4 := by fin_cases j <;> decide
    have hnd : ([v j, c0, v (j + 1), c1, v (j + 2), v (j + 3), c3, v (j + 4)] : List V).Nodup := by
      simp [
        (hapex_disj j j c0 hc0a hc0b).symm,
        (hapex_disj (j + 1) j c1 hc1a hc1b).symm,
        (hapex_disj (j + 3) j c3 hc3a hc3b).symm,
        (hapex_disj j (j + 1) c0 hc0a hc0b),
        (hapex_disj j (j + 2) c0 hc0a hc0b),
        (hapex_disj j (j + 3) c0 hc0a hc0b),
        (hapex_disj j (j + 4) c0 hc0a hc0b),
        (hapex_disj (j + 1) (j + 1) c1 hc1a hc1b).symm,
        (hapex_disj (j + 1) (j + 2) c1 hc1a hc1b),
        (hapex_disj (j + 1) (j + 3) c1 hc1a hc1b),
        (hapex_disj (j + 1) (j + 4) c1 hc1a hc1b),
        (hapex_disj (j + 3) (j + 1) c3 hc3a hc3b).symm,
        (hapex_disj (j + 3) (j + 2) c3 hc3a hc3b).symm,
        (hapex_disj (j + 3) (j + 3) c3 hc3a hc3b).symm,
        (hapex_disj (j + 3) (j + 4) c3 hc3a hc3b),
        hapex_ne j (j + 1) c0 c1 h01 hc0a hc0b hc1a hc1b,
        hapex_ne j (j + 3) c0 c3 h03 hc0a hc0b hc3a hc3b,
        hapex_ne (j + 1) (j + 3) c1 c3 h13 hc1a hc1b hc3a hc3b,
        hvn _ _ h01, hvn _ _ h02, hvn _ _ h03, hvn _ _ h04,
        hvn _ _ h12, hvn _ _ h13, hvn _ _ h14,
        hvn _ _ h23, hvn _ _ h24, hvn _ _ h34]
    exact no_c8_of_eight hnopow hnd hc0a hc0b.symm hc1a hc1b'.symm e23 hc3a hc3b'.symm e40
  have ht0 := hadj_tri 0
  have ht1 := hadj_tri 1
  have ht2 := hadj_tri 2
  have ht3 := hadj_tri 3
  have ht4 := hadj_tri 4
  change isTri 4 ∨ isTri 0 at ht4
  by_cases p0 : isTri 0
  · by_cases p1 : isTri 1
    · rcases ht2 with p2 | p3
      · exact hshape1 0 p0 p1 p2
      · exact hshape2 0 p0 p1 p3
    · have p2 : isTri 2 := ht1.resolve_left p1
      rcases ht3 with p3 | p4
      · exact hshape2 2 p2 p3 p0
      · exact hshape2 4 p4 p0 p2
  · have p1 : isTri 1 := ht0.resolve_left p0
    have p4 : isTri 4 := ht4.resolve_right p0
    rcases ht2 with p2 | p3
    · exact hshape2 1 p1 p2 p4
    · exact hshape2 3 p3 p4 p1

/-- Theorem 5 (`⊑` form): `cycleGraph 5` is not contained in `G`. -/
theorem clawfree_no_c5 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ cycleGraph 5 ⊑ G := by
  intro hsub
  obtain ⟨v, c, hc, hlen⟩ := (cycleGraph_isContained_iff (by decide : 2 < 5)).mp hsub
  exact clawfree_no_c5_walk hmin hc4 hcf hnopow v c hc hlen

/-- Theorem 6: Every non-triangle edge lies on a `(2^k + 1)`-cycle with `3 ≤ k`. -/
theorem clawfree_cov_ge_3 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcov : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ a b, G.Adj a b → (∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
      ∃ (k : ℕ) (w : V) (c : G.Walk w w),
        3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges := by
  intro a b hab hnt
  obtain ⟨k, w, c, hk1, hc, hlen, hmem⟩ := hcov a b hab
  have hk_ne1 : k ≠ 1 := by
    intro h1
    subst h1
    obtain ⟨t, hat, htb⟩ := mem_edges_cycle_len_three_common_neighbor c (by simpa using hlen) hmem
    exact hnt t ⟨hat, htb⟩
  have hk_ne2 : k ≠ 2 := by
    intro h2
    subst h2
    exact clawfree_no_c5_walk hmin hc4 hcf hnopow w c hc (by simpa using hlen)
  exact ⟨k, w, c, by omega, hc, hlen, hmem⟩

end GlobalStructure

section BowtieOrderBound

/-- Each of the four neighbors `u` of a bowtie center `z` spawns a 5-vertex branch `(W, P, X)`
disjoint from the bowtie `{z, u, u', v1, v2}` with short and detoured paths to `u`. -/
lemma clawfree_bowtie_branch {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {z u u' v1 v2 : V}
    (huu' : u ≠ u') (huv1 : u ≠ v1) (huv2 : u ≠ v2)
    (hzu : G.Adj z u) (hzu' : G.Adj z u') (hzv1 : G.Adj z v1) (hzv2 : G.Adj z v2)
    (huu'_adj : G.Adj u u')
    (hnuv1 : ¬ G.Adj u v1) (hnuv2 : ¬ G.Adj u v2)
    (hL_all : ∀ w, G.Adj z w → w = u ∨ w = u' ∨ w = v1 ∨ w = v2) :
    ∃ W P X : Finset V,
      Disjoint W P ∧ Disjoint W X ∧ Disjoint P X ∧
      (W ∪ P ∪ X).card = 5 ∧
      (∀ t ∈ W ∪ P ∪ X, t ≠ z ∧ t ≠ u ∧ t ≠ u' ∧ t ≠ v1 ∧ t ≠ v2) ∧
      (∀ w ∈ W, G.Adj u w) ∧
      (∀ p ∈ P, (∃ w ∈ W, G.Adj w p) ∧
        (∃ w1 ∈ W, ∃ m ∈ W ∪ P, w1 ≠ m ∧ m ≠ p ∧ w1 ≠ p ∧ G.Adj w1 m ∧ G.Adj m p)) ∧
      (∀ x ∈ X, ∃ w ∈ W, ∃ p ∈ P, w ≠ p ∧ w ≠ x ∧ p ≠ x ∧ G.Adj w p ∧ G.Adj p x) := by
  have noC5 := clawfree_no_c5_walk hmin hc4 hcf hnopow
  have hnotL_of_adj_u : ∀ w : V, G.Adj u w → w ≠ z → w ≠ u' →
      w ≠ z ∧ w ≠ u ∧ w ≠ u' ∧ w ≠ v1 ∧ w ≠ v2 := by
    intro w huw hwz hwu'
    refine ⟨hwz, huw.ne.symm, hwu', ?_, ?_⟩
    · intro h; subst h; exact hnuv1 huw
    · intro h; subst h; exact hnuv2 huw
  have hnotL_of_step2 : ∀ w p : V, G.Adj u w → G.Adj w p →
      (w ≠ z ∧ w ≠ u ∧ w ≠ u' ∧ w ≠ v1 ∧ w ≠ v2) →
      p ≠ u → ¬ G.Adj u' w →
      p ≠ z ∧ p ≠ u ∧ p ≠ u' ∧ p ≠ v1 ∧ p ≠ v2 := by
    intro w p huw hwp ⟨hwz, hwu, hwu', hwv1, hwv2⟩ hpu hnu'w
    refine ⟨?_, hpu, ?_, ?_, ?_⟩
    · intro h; subst p
      rcases hL_all w hwp.symm with rfl | rfl | rfl | rfl
      · exact hwu rfl
      · exact hwu' rfl
      · exact hwv1 rfl
      · exact hwv2 rfl
    · intro h; subst p; exact hnu'w hwp.symm
    · intro h; subst p
      exact hwz (hc4 u v1 w z huv1 huw hwp.symm hzu.symm hzv1.symm)
    · intro h; subst p
      exact hwz (hc4 u v2 w z huv2 huw hwp.symm hzu.symm hzv2.symm)
  have hnotL_of_step3 : ∀ w p x : V, G.Adj u w → G.Adj w p → G.Adj p x →
      (w ≠ z ∧ w ≠ u ∧ w ≠ u' ∧ w ≠ v1 ∧ w ≠ v2) →
      (p ≠ z ∧ p ≠ u ∧ p ≠ u' ∧ p ≠ v1 ∧ p ≠ v2) →
      ¬ G.Adj u p →
      x ≠ z ∧ x ≠ u ∧ x ≠ u' ∧ x ≠ v1 ∧ x ≠ v2 := by
    intro w p x huw hwp hpx ⟨hwz, hwu, hwu', hwv1, hwv2⟩ ⟨hpz, hpu, hpu', hpv1, hpv2⟩ hnup
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst x
      rcases hL_all p hpx.symm with rfl | rfl | rfl | rfl
      · exact hpu rfl
      · exact hpu' rfl
      · exact hpv1 rfl
      · exact hpv2 rfl
    · intro h; subst x; exact hnup hpx.symm
    · intro h; subst x
      exact hwu' (hc4 u p w u' hpu.symm huw hwp.symm huu'_adj hpx)
    · intro h; subst x
      have hnd : ([z, u, w, p, v1] : List V).Nodup := by
        simp [hzu.ne, hwz.symm, hpz.symm, hzv1.ne, hwu.symm, hpu.symm, huv1,
          hwp.ne, hwv1, hpv1]
      exact no_c5_of_five noC5 hnd hzu huw hwp hpx hzv1.symm
    · intro h; subst x
      have hnd : ([z, u, w, p, v2] : List V).Nodup := by
        simp [hzu.ne, hwz.symm, hpz.symm, hzv2.ne, hwu.symm, hpu.symm, huv2,
          hwp.ne, hwv2, hpv2]
      exact no_c5_of_five noC5 hnd hzu huw hwp hpx hzv2.symm
  rcases clawfree_deg_3_or_4 hmin hc4 hcf u with hdegu3 | hdegu4
  · -- Case A: deg(u) = 3
    obtain ⟨w, hwz, hwu', huw, hnt_uw, hdegw3⟩ :=
      clawfree_deg3_other_neighbor hmin hc4 hcf hdegu3 hzu.symm huu'_adj hzu'
    have hwL := hnotL_of_adj_u w huw hwz hwu'
    have hnu'w : ¬ G.Adj u' w := fun h => hnt_uw u' ⟨huu'_adj, h.symm⟩
    obtain ⟨p, q, hpq, hpu, hqu, hwp, hwq, epq, hnup, hnuq⟩ :=
      clawfree_deg3_tri_of_nontri hmin hc4 hcf hdegw3 huw.symm (fun t ⟨h1, h2⟩ => hnt_uw t ⟨h2, h1⟩)
    have hpL := hnotL_of_step2 w p huw hwp hwL hpu hnu'w
    have hqL := hnotL_of_step2 w q huw hwq hwL hqu hnu'w
    obtain ⟨x, hxw, hxq, hpx, hnwx, hnqx⟩ := clawfree_tri_ext_neighbor hmin hc4 hcf hwp.symm epq hwq
    obtain ⟨y, hyw, hyp, hqy, hnwy, hnpy⟩ := clawfree_tri_ext_neighbor hmin hc4 hcf hwq.symm epq.symm hwp
    have hxL := hnotL_of_step3 w p x huw hwp hpx hwL hpL hnup
    have hyL := hnotL_of_step3 w q y huw hwq hqy hwL hqL hnuq
    have hxy : x ≠ y := fun h => by
      subst h
      exact hxw (hc4 p q x w hpq hpx hqy hwp.symm hwq.symm)
    have hWP : Disjoint ({w} : Finset V) {p, q} := by simp [hwp.ne, hwq.ne]
    have hWX : Disjoint ({w} : Finset V) {x, y} := by simp [hxw.symm, hyw.symm]
    have hPX : Disjoint ({p, q} : Finset V) {x, y} := by
      simp [Finset.disjoint_left, hpx.ne, hyp.symm, hxq.symm, hqy.ne]
    refine ⟨{w}, {p, q}, {x, y}, hWP, hWX, hPX, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hWX, hPX⟩),
        Finset.card_union_of_disjoint hWP,
        Finset.card_singleton, Finset.card_pair hpq, Finset.card_pair hxy]
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with (rfl | rfl | rfl) | (rfl | rfl)
      · exact hwL
      · exact hpL
      · exact hqL
      · exact hxL
      · exact hyL
    · intro t ht; simp only [Finset.mem_singleton] at ht; subst ht; exact huw
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨⟨w, Finset.mem_singleton_self w, hwp⟩,
          ⟨w, Finset.mem_singleton_self w, q, by simp, hwq.ne, hpq.symm, hwp.ne, hwq, epq.symm⟩⟩
      · exact ⟨⟨w, Finset.mem_singleton_self w, hwq⟩,
          ⟨w, Finset.mem_singleton_self w, p, by simp, hwp.ne, hpq, hwq.ne, hwp, epq⟩⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨w, Finset.mem_singleton_self w, p, by simp, hwp.ne, hxw.symm, hpx.ne, hwp, hpx⟩
      · exact ⟨w, Finset.mem_singleton_self w, q, by simp, hwq.ne, hyw.symm, hqy.ne, hwq, hqy⟩
  · -- Case B: deg(u) = 4
    obtain ⟨w1, w2, hw12, hw1z, hw1u', hw2z, hw2u', huw1, huw2, ew12,
      _, _, hnu'w1, hnu'w2⟩ := clawfree_deg4_other_tri hc4 hcf hdegu4 hzu.symm huu'_adj hzu'
    have hw1L := hnotL_of_adj_u w1 huw1 hw1z hw1u'
    have hw2L := hnotL_of_adj_u w2 huw2 hw2z hw2u'
    obtain ⟨p2, hp2u, hp2w1, hw2p2, hnup2, hnw1p2⟩ :=
      clawfree_tri_ext_neighbor hmin hc4 hcf huw2.symm ew12.symm huw1
    have hp2L := hnotL_of_step2 w2 p2 huw2 hw2p2 hw2L hp2u hnu'w2
    rcases clawfree_deg_3_or_4 hmin hc4 hcf w1 with hdegw1_3 | hdegw1_4
    · -- Subcase B2: deg(w1) = 3
      obtain ⟨p1, hp1u, hp1w2, hw1p1, hnt_w1p1, hdegp1_3⟩ :=
        clawfree_deg3_other_neighbor hmin hc4 hcf hdegw1_3 huw1.symm ew12 huw2
      have hp1L := hnotL_of_step2 w1 p1 huw1 hw1p1 hw1L hp1u hnu'w1
      have hnup1 : ¬ G.Adj u p1 := fun h => hnt_w1p1 u ⟨huw1.symm, h.symm⟩
      have hnw2p1 : ¬ G.Adj w2 p1 := fun h => hnt_w1p1 w2 ⟨ew12, h.symm⟩
      have hp12 : p1 ≠ p2 := fun h => by
        subst h
        exact hp1u (hc4 w1 w2 p1 u hw12 hw1p1 hw2p2 huw1.symm huw2.symm)
      obtain ⟨x1, _, _, hx1w1, _, hp1x1, _, _, _, _⟩ :=
        clawfree_deg3_tri_of_nontri hmin hc4 hcf hdegp1_3 hw1p1.symm
          (fun t ⟨h1, h2⟩ => hnt_w1p1 t ⟨h2, h1⟩)
      have hx1L := hnotL_of_step3 w1 p1 x1 huw1 hw1p1 hp1x1 hw1L hp1L hnup1
      have hx1w2 : x1 ≠ w2 := fun h => by subst h; exact hnw2p1 hp1x1.symm
      have hx1p2 : x1 ≠ p2 := fun h => by
        subst x1
        have hnd : ([u, w1, p1, p2, w2] : List V).Nodup := by
          simp [huw1.ne, hp1u.symm, hp2u.symm, huw2.ne,
            hw1p1.ne, hp2w1.symm, hw12, hp12, hp1w2, hw2p2.ne.symm]
        exact no_c5_of_five noC5 hnd huw1 hw1p1 hp1x1 hw2p2.symm huw2.symm
      have hWP : Disjoint ({w1, w2} : Finset V) {p1, p2} := by
        simp [Finset.disjoint_left, hw1p1.ne, hp2w1.symm, hp1w2.symm, hw2p2.ne]
      have hWX : Disjoint ({w1, w2} : Finset V) {x1} := by
        simp [Finset.disjoint_left, hx1w1.symm, hx1w2.symm]
      have hPX : Disjoint ({p1, p2} : Finset V) {x1} := by
        simp [Finset.disjoint_left, hp1x1.ne, hx1p2.symm]
      refine ⟨{w1, w2}, {p1, p2}, {x1}, hWP, hWX, hPX, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hWX, hPX⟩),
          Finset.card_union_of_disjoint hWP,
          Finset.card_pair hw12, Finset.card_pair hp12, Finset.card_singleton]
      · intro t ht
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ((rfl | rfl) | (rfl | rfl)) | rfl
        · exact hw1L
        · exact hw2L
        · exact hp1L
        · exact hp2L
        · exact hx1L
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact huw1
        · exact huw2
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨⟨w1, by simp, hw1p1⟩,
            ⟨w2, by simp, w1, by simp, hw12.symm, hw1p1.ne, hp1w2.symm, ew12.symm, hw1p1⟩⟩
        · exact ⟨⟨w2, by simp, hw2p2⟩,
            ⟨w1, by simp, w2, by simp, hw12, hw2p2.ne, hp2w1.symm, ew12, hw2p2⟩⟩
      · intro t ht
        simp only [Finset.mem_singleton] at ht; subst ht
        exact ⟨w1, by simp, p1, by simp, hw1p1.ne, hx1w1.symm, hp1x1.ne, hw1p1, hp1x1⟩
    · -- Subcase B1: deg(w1) = 4
      obtain ⟨p1, p1', hp11', hp1u, hp1w2, hp1'u, hp1'w2, hw1p1, hw1p1', _, _, _, _, _⟩ :=
        clawfree_deg4_other_tri hc4 hcf hdegw1_4 huw1.symm ew12 huw2
      have hp1L := hnotL_of_step2 w1 p1 huw1 hw1p1 hw1L hp1u hnu'w1
      have hp1'L := hnotL_of_step2 w1 p1' huw1 hw1p1' hw1L hp1'u hnu'w1
      have hp12 : p1 ≠ p2 := fun h => by
        subst h
        exact hp1u (hc4 w1 w2 p1 u hw12 hw1p1 hw2p2 huw1.symm huw2.symm)
      have hp1'2 : p1' ≠ p2 := fun h => by
        subst h
        exact hp1'u (hc4 w1 w2 p1' u hw12 hw1p1' hw2p2 huw1.symm huw2.symm)
      have hWP : Disjoint ({w1, w2} : Finset V) {p1, p1', p2} := by
        simp [Finset.disjoint_left, hw1p1.ne, hw1p1'.ne, hp2w1.symm, hp1w2.symm, hp1'w2.symm, hw2p2.ne]
      refine ⟨{w1, w2}, {p1, p1', p2}, ∅, hWP, Finset.disjoint_empty_right _,
        Finset.disjoint_empty_right _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.union_empty, Finset.card_union_of_disjoint hWP, Finset.card_pair hw12,
          Finset.card_insert_of_notMem (by simp [hp11', hp12]), Finset.card_pair hp1'2]
      · intro t ht
        simp only [Finset.union_empty, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at ht
        rcases ht with (rfl | rfl) | (rfl | rfl | rfl)
        · exact hw1L
        · exact hw2L
        · exact hp1L
        · exact hp1'L
        · exact hp2L
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact huw1
        · exact huw2
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨⟨w1, by simp, hw1p1⟩,
            ⟨w2, by simp, w1, by simp, hw12.symm, hw1p1.ne, hp1w2.symm, ew12.symm, hw1p1⟩⟩
        · exact ⟨⟨w1, by simp, hw1p1'⟩,
            ⟨w2, by simp, w1, by simp, hw12.symm, hw1p1'.ne, hp1'w2.symm, ew12.symm, hw1p1'⟩⟩
        · exact ⟨⟨w2, by simp, hw2p2⟩,
            ⟨w1, by simp, w2, by simp, hw12, hw2p2.ne, hp2w1.symm, ew12, hw2p2⟩⟩
      · intro t ht; exact (Finset.notMem_empty t ht).elim

/-- Any two branches from distinct neighbors `u, v` of a bowtie center `z` are completely disjoint. -/
lemma clawfree_bowtie_branches_disjoint {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {z u v : V} (huv : u ≠ v) (hzu : G.Adj z u) (hzv : G.Adj z v)
    (hL : Finset V) (hzL : z ∈ hL) (huL : u ∈ hL) (hvL : v ∈ hL)
    (hdiff : ¬ G.Adj u v → ∃ u' v' : V,
      u' ∈ hL ∧ v' ∈ hL ∧ u' ≠ z ∧ u' ≠ u ∧ u' ≠ v ∧ v' ≠ z ∧ v' ≠ u ∧ v' ≠ v ∧ u' ≠ v' ∧
      G.Adj z u' ∧ G.Adj u' u ∧ G.Adj v v' ∧ G.Adj v' z)
    {W1 P1 X1 W2 P2 X2 : Finset V}
    (hdisj1L : ∀ t ∈ W1 ∪ P1 ∪ X1, t ∉ hL)
    (hdisj2L : ∀ t ∈ W2 ∪ P2 ∪ X2, t ∉ hL)
    (hW1 : ∀ w ∈ W1, G.Adj u w)
    (hW2 : ∀ w ∈ W2, G.Adj v w)
    (hP1 : ∀ p ∈ P1, (∃ w ∈ W1, G.Adj w p) ∧
      (∃ w1 ∈ W1, ∃ m ∈ W1 ∪ P1, w1 ≠ m ∧ m ≠ p ∧ w1 ≠ p ∧ G.Adj w1 m ∧ G.Adj m p))
    (hP2 : ∀ p ∈ P2, (∃ w ∈ W2, G.Adj w p) ∧
      (∃ w1 ∈ W2, ∃ m ∈ W2 ∪ P2, w1 ≠ m ∧ m ≠ p ∧ w1 ≠ p ∧ G.Adj w1 m ∧ G.Adj m p))
    (hX1 : ∀ x ∈ X1, ∃ w ∈ W1, ∃ p ∈ P1, w ≠ p ∧ w ≠ x ∧ p ≠ x ∧ G.Adj w p ∧ G.Adj p x)
    (hX2 : ∀ x ∈ X2, ∃ w ∈ W2, ∃ p ∈ P2, w ≠ p ∧ w ≠ x ∧ p ≠ x ∧ G.Adj w p ∧ G.Adj p x) :
    Disjoint (W1 ∪ P1 ∪ X1) (W2 ∪ P2 ∪ X2) := by
  have noC5 := clawfree_no_c5_walk hmin hc4 hcf hnopow
  have hW1_L : ∀ {w}, w ∈ W1 → ∀ s ∈ hL, w ≠ s := fun hw s hs h =>
    hdisj1L _ (by simp [hw]) (h ▸ hs)
  have hP1_L : ∀ {p}, p ∈ P1 → ∀ s ∈ hL, p ≠ s := fun hp s hs h =>
    hdisj1L _ (by simp [hp]) (h ▸ hs)
  have hX1_L : ∀ {x}, x ∈ X1 → ∀ s ∈ hL, x ≠ s := fun hx s hs h =>
    hdisj1L _ (by simp [hx]) (h ▸ hs)
  have hWP1_L : ∀ {m}, m ∈ W1 ∪ P1 → ∀ s ∈ hL, m ≠ s := fun hm s hs h =>
    hdisj1L _ (Finset.mem_union_left X1 hm) (h ▸ hs)
  have hW2_L : ∀ {w}, w ∈ W2 → ∀ s ∈ hL, w ≠ s := fun hw s hs h =>
    hdisj2L _ (by simp [hw]) (h ▸ hs)
  have hP2_L : ∀ {p}, p ∈ P2 → ∀ s ∈ hL, p ≠ s := fun hp s hs h =>
    hdisj2L _ (by simp [hp]) (h ▸ hs)
  -- D1: W1 ∩ W2 = ∅
  have hD1 : Disjoint W1 W2 := Finset.disjoint_left.mpr fun w hw1 hw2 =>
    hW1_L hw1 z hzL (hc4 u v w z huv (hW1 w hw1) (hW2 w hw2) hzu.symm hzv.symm)
  -- D2: no edge between W1 and W2
  have hD2 : ∀ w1 ∈ W1, ∀ w2 ∈ W2, ¬ G.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 hadj
    have hw12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hD1 hw1 (h ▸ hw2)
    by_cases huv_adj : G.Adj u v
    · have huw2 : u ≠ w2 := (hW2_L hw2 u huL).symm
      exact hW1_L hw1 v hvL
        (hc4 u w2 w1 v huw2 (hW1 w1 hw1) hadj.symm huv_adj (hW2 w2 hw2).symm)
    · have hnd : ([z, u, w1, w2, v] : List V).Nodup := by
        simp [hzu.ne, (hW1_L hw1 z hzL).symm, (hW2_L hw2 z hzL).symm, hzv.ne,
          (hW1_L hw1 u huL).symm, (hW2_L hw2 u huL).symm, huv,
          hw12, hW1_L hw1 v hvL, hW2_L hw2 v hvL]
      exact no_c5_of_five noC5 hnd hzu (hW1 w1 hw1) hadj (hW2 w2 hw2).symm hzv.symm
  -- D3: W1 ∩ P2 = ∅ and P1 ∩ W2 = ∅
  have hD3a : Disjoint W1 P2 := Finset.disjoint_left.mpr fun w1 hw1 hw1P2 => by
    obtain ⟨⟨w2, hw2, hadj⟩, _⟩ := hP2 w1 hw1P2
    exact hD2 w1 hw1 w2 hw2 hadj.symm
  have hD3b : Disjoint P1 W2 := Finset.disjoint_left.mpr fun p1 hp1 hp1W2 => by
    obtain ⟨⟨w1, hw1, hadj⟩, _⟩ := hP1 p1 hp1
    exact hD2 w1 hw1 p1 hp1W2 hadj
  -- D4: P1 ∩ P2 = ∅
  have hD4 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨⟨w1, hw1, hw1p⟩, _⟩ := hP1 p hp1
    obtain ⟨⟨w2, hw2, hw2p⟩, _⟩ := hP2 p hp2
    have hw12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hD1 hw1 (h ▸ hw2)
    by_cases huv_adj : G.Adj u v
    · have hnd : ([u, w1, p, w2, v] : List V).Nodup := by
        simp [(hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
          (hW2_L hw2 u huL).symm, huv,
          hw1p.ne, hw12, hW1_L hw1 v hvL,
          hw2p.ne.symm, hP1_L hp1 v hvL, hW2_L hw2 v hvL]
      exact no_c5_of_five noC5 hnd (hW1 w1 hw1) hw1p hw2p.symm (hW2 w2 hw2).symm huv_adj.symm
    · obtain ⟨u', v', hu'L, hv'L, hu'z, hu'u, hu'v, hv'z, hv'u, hv'v, hu'v',
        hzu', hu'u_adj, hvv'_adj, hv'z_adj⟩ := hdiff huv_adj
      have hnd : ([z, u', u, w1, p, w2, v, v'] : List V).Nodup := by
        simp [hu'z.symm, hzu.ne, (hW1_L hw1 z hzL).symm,
          (hP1_L hp1 z hzL).symm, (hW2_L hw2 z hzL).symm,
          hzv.ne, hv'z.symm,
          hu'u, (hW1_L hw1 u' hu'L).symm, (hP1_L hp1 u' hu'L).symm,
          (hW2_L hw2 u' hu'L).symm, hu'v, hu'v',
          (hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
          (hW2_L hw2 u huL).symm, huv, hv'u.symm,
          hw1p.ne, hw12, hW1_L hw1 v hvL, hW1_L hw1 v' hv'L,
          hw2p.ne.symm, hP1_L hp1 v hvL, hP1_L hp1 v' hv'L,
          hW2_L hw2 v hvL, hW2_L hw2 v' hv'L, hv'v.symm]
      exact no_c8_of_eight hnopow hnd hzu' hu'u_adj (hW1 w1 hw1) hw1p hw2p.symm
        (hW2 w2 hw2).symm hvv'_adj hv'z_adj
  have hWP_disj : Disjoint (W1 ∪ P1) (W2 ∪ P2) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hD1, hD3a⟩,
       Finset.disjoint_union_right.mpr ⟨hD3b, hD4⟩⟩
  have hWW_ne : ∀ {a b}, a ∈ W1 → b ∈ W2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hD1 ha (h ▸ hb)
  have hWP_ne : ∀ {a b}, a ∈ W1 → b ∈ P2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hD3a ha (h ▸ hb)
  have hPW_ne : ∀ {a b}, a ∈ P1 → b ∈ W2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hD3b ha (h ▸ hb)
  have hPP_ne : ∀ {a b}, a ∈ P1 → b ∈ P2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hD4 ha (h ▸ hb)
  have hMP_ne : ∀ {a b}, a ∈ W1 ∪ P1 → b ∈ P2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hWP_disj ha (h ▸ Finset.mem_union_right W2 hb)
  have hMW_ne : ∀ {a b}, a ∈ W1 ∪ P1 → b ∈ W2 → a ≠ b := fun ha hb h =>
    Finset.disjoint_left.mp hWP_disj ha (h ▸ Finset.mem_union_left P2 hb)
  -- D5: no edge between P1 and W2, nor between P2 and W1
  have hD5a : ∀ p1 ∈ P1, ∀ w2 ∈ W2, ¬ G.Adj p1 w2 := by
    intro p1 hp1 w2 hw2 hadj
    obtain ⟨⟨w1, hw1, hw1p1⟩, _⟩ := hP1 p1 hp1
    have hw12 : w1 ≠ w2 := hWW_ne hw1 hw2
    have hp1w2 : p1 ≠ w2 := hPW_ne hp1 hw2
    by_cases huv_adj : G.Adj u v
    · have hnd : ([u, w1, p1, w2, v] : List V).Nodup := by
        simp [(hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
          (hW2_L hw2 u huL).symm, huv,
          hw1p1.ne, hw12, hW1_L hw1 v hvL,
          hp1w2, hP1_L hp1 v hvL, hW2_L hw2 v hvL]
      exact no_c5_of_five noC5 hnd (hW1 w1 hw1) hw1p1 hadj (hW2 w2 hw2).symm huv_adj.symm
    · obtain ⟨u', v', hu'L, hv'L, hu'z, hu'u, hu'v, hv'z, hv'u, hv'v, hu'v',
        hzu', hu'u_adj, hvv'_adj, hv'z_adj⟩ := hdiff huv_adj
      have hnd : ([z, u', u, w1, p1, w2, v, v'] : List V).Nodup := by
        simp [hu'z.symm, hzu.ne, (hW1_L hw1 z hzL).symm,
          (hP1_L hp1 z hzL).symm, (hW2_L hw2 z hzL).symm,
          hzv.ne, hv'z.symm,
          hu'u, (hW1_L hw1 u' hu'L).symm, (hP1_L hp1 u' hu'L).symm,
          (hW2_L hw2 u' hu'L).symm, hu'v, hu'v',
          (hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
          (hW2_L hw2 u huL).symm, huv, hv'u.symm,
          hw1p1.ne, hw12, hW1_L hw1 v hvL, hW1_L hw1 v' hv'L,
          hp1w2, hP1_L hp1 v hvL, hP1_L hp1 v' hv'L,
          hW2_L hw2 v hvL, hW2_L hw2 v' hv'L, hv'v.symm]
      exact no_c8_of_eight hnopow hnd hzu' hu'u_adj (hW1 w1 hw1) hw1p1 hadj
        (hW2 w2 hw2).symm hvv'_adj hv'z_adj
  have hD5b : ∀ p2 ∈ P2, ∀ w1 ∈ W1, ¬ G.Adj p2 w1 := by
    intro p2 hp2 w1 hw1 hadj
    obtain ⟨⟨w2, hw2, hw2p2⟩, _⟩ := hP2 p2 hp2
    have hw12 : w1 ≠ w2 := hWW_ne hw1 hw2
    have hw1p2 : w1 ≠ p2 := hWP_ne hw1 hp2
    by_cases huv_adj : G.Adj u v
    · have hnd : ([u, w1, p2, w2, v] : List V).Nodup := by
        simp [(hW1_L hw1 u huL).symm, (hP2_L hp2 u huL).symm,
          (hW2_L hw2 u huL).symm, huv,
          hw1p2, hw12, hW1_L hw1 v hvL,
          hw2p2.ne.symm, hP2_L hp2 v hvL, hW2_L hw2 v hvL]
      exact no_c5_of_five noC5 hnd (hW1 w1 hw1) hadj.symm hw2p2.symm (hW2 w2 hw2).symm huv_adj.symm
    · obtain ⟨u', v', hu'L, hv'L, hu'z, hu'u, hu'v, hv'z, hv'u, hv'v, hu'v',
        hzu', hu'u_adj, hvv'_adj, hv'z_adj⟩ := hdiff huv_adj
      have hnd : ([z, u', u, w1, p2, w2, v, v'] : List V).Nodup := by
        simp [hu'z.symm, hzu.ne, (hW1_L hw1 z hzL).symm,
          (hP2_L hp2 z hzL).symm, (hW2_L hw2 z hzL).symm,
          hzv.ne, hv'z.symm,
          hu'u, (hW1_L hw1 u' hu'L).symm, (hP2_L hp2 u' hu'L).symm,
          (hW2_L hw2 u' hu'L).symm, hu'v, hu'v',
          (hW1_L hw1 u huL).symm, (hP2_L hp2 u huL).symm,
          (hW2_L hw2 u huL).symm, huv, hv'u.symm,
          hw1p2, hw12, hW1_L hw1 v hvL, hW1_L hw1 v' hv'L,
          hw2p2.ne.symm, hP2_L hp2 v hvL, hP2_L hp2 v' hv'L,
          hW2_L hw2 v hvL, hW2_L hw2 v' hv'L, hv'v.symm]
      exact no_c8_of_eight hnopow hnd hzu' hu'u_adj (hW1 w1 hw1) hadj.symm hw2p2.symm
        (hW2 w2 hw2).symm hvv'_adj hv'z_adj
  -- D6: no edge between P1 and P2
  have hD6 : ∀ p1 ∈ P1, ∀ p2 ∈ P2, ¬ G.Adj p1 p2 := by
    intro p1 hp1 p2 hp2 hadj
    obtain ⟨⟨w2, hw2, hw2p2⟩, _⟩ := hP2 p2 hp2
    by_cases huv_adj : G.Adj u v
    · obtain ⟨_, ⟨w1, hw1, m1, hm1, hw1m1, hm1p1, hw1p1, ew1m1, em1p1⟩⟩ := hP1 p1 hp1
      have hnd : ([z, u, w1, m1, p1, p2, w2, v] : List V).Nodup := by
        simp [hzu.ne, (hW1_L hw1 z hzL).symm, (hWP1_L hm1 z hzL).symm,
          (hP1_L hp1 z hzL).symm, (hP2_L hp2 z hzL).symm,
          (hW2_L hw2 z hzL).symm, hzv.ne,
          (hW1_L hw1 u huL).symm, (hWP1_L hm1 u huL).symm,
          (hP1_L hp1 u huL).symm, (hP2_L hp2 u huL).symm,
          (hW2_L hw2 u huL).symm, huv,
          hw1m1, hw1p1, hWP_ne hw1 hp2, hWW_ne hw1 hw2, hW1_L hw1 v hvL,
          hm1p1, hMP_ne hm1 hp2, hMW_ne hm1 hw2, hWP1_L hm1 v hvL,
          hPP_ne hp1 hp2, hPW_ne hp1 hw2, hP1_L hp1 v hvL,
          hw2p2.ne.symm, hP2_L hp2 v hvL, hW2_L hw2 v hvL]
      exact no_c8_of_eight hnopow hnd hzu (hW1 w1 hw1) ew1m1 em1p1 hadj hw2p2.symm
        (hW2 w2 hw2).symm hzv.symm
    · obtain ⟨⟨w1, hw1, hw1p1⟩, _⟩ := hP1 p1 hp1
      obtain ⟨u', _, hu'L, _, hu'z, hu'u, hu'v, _, _, _, _, hzu', hu'u_adj, _, _⟩ := hdiff huv_adj
      have hnd : ([z, u', u, w1, p1, p2, w2, v] : List V).Nodup := by
        simp [hu'z.symm, hzu.ne, (hW1_L hw1 z hzL).symm,
          (hP1_L hp1 z hzL).symm, (hP2_L hp2 z hzL).symm,
          (hW2_L hw2 z hzL).symm, hzv.ne,
          hu'u, (hW1_L hw1 u' hu'L).symm, (hP1_L hp1 u' hu'L).symm,
          (hP2_L hp2 u' hu'L).symm, (hW2_L hw2 u' hu'L).symm, hu'v,
          (hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
          (hP2_L hp2 u huL).symm, (hW2_L hw2 u huL).symm, huv,
          hw1p1.ne, hWP_ne hw1 hp2, hWW_ne hw1 hw2, hW1_L hw1 v hvL,
          hPP_ne hp1 hp2, hPW_ne hp1 hw2, hP1_L hp1 v hvL,
          hw2p2.ne.symm, hP2_L hp2 v hvL, hW2_L hw2 v hvL]
      exact no_c8_of_eight hnopow hnd hzu' hu'u_adj (hW1 w1 hw1) hw1p1 hadj hw2p2.symm
        (hW2 w2 hw2).symm hzv.symm
  -- D7: X1 ∩ X2 = ∅
  have hD7 : Disjoint X1 X2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨w1, hw1, p1, hp1, hw1p1, hw1x, hp1x, ew1p1, ep1x⟩ := hX1 x hx1
    obtain ⟨w2, hw2, p2, hp2, hw2p2, hw2x, hp2x, ew2p2, ep2x⟩ := hX2 x hx2
    have hnd : ([z, u, w1, p1, x, p2, w2, v] : List V).Nodup := by
      simp [hzu.ne, (hW1_L hw1 z hzL).symm, (hP1_L hp1 z hzL).symm,
        (hX1_L hx1 z hzL).symm, (hP2_L hp2 z hzL).symm,
        (hW2_L hw2 z hzL).symm, hzv.ne,
        (hW1_L hw1 u huL).symm, (hP1_L hp1 u huL).symm,
        (hX1_L hx1 u huL).symm, (hP2_L hp2 u huL).symm,
        (hW2_L hw2 u huL).symm, huv,
        hw1p1, hw1x, hWP_ne hw1 hp2, hWW_ne hw1 hw2, hW1_L hw1 v hvL,
        hp1x, hPP_ne hp1 hp2, hPW_ne hp1 hw2, hP1_L hp1 v hvL,
        hp2x.symm, hw2x.symm, hX1_L hx1 v hvL,
        hw2p2.symm, hP2_L hp2 v hvL, hW2_L hw2 v hvL]
    exact no_c8_of_eight hnopow hnd hzu (hW1 w1 hw1) ew1p1 ep1x ep2x.symm ew2p2.symm
      (hW2 w2 hw2).symm hzv.symm
  -- Assemble full disjointness
  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
  · refine Finset.disjoint_union_right.mpr ⟨hWP_disj, ?_⟩
    exact Finset.disjoint_left.mpr fun t ht1 htX2 => by
      obtain ⟨_, _, p2, hp2, _, _, _, _, ep2t⟩ := hX2 t htX2
      rcases Finset.mem_union.mp ht1 with htW1 | htP1
      · exact hD5b p2 hp2 t htW1 ep2t
      · exact hD6 t htP1 p2 hp2 ep2t.symm
  · refine Finset.disjoint_union_right.mpr ⟨?_, hD7⟩
    exact Finset.disjoint_left.mpr fun x hx1 ht2 => by
      obtain ⟨_, _, p1, hp1, _, _, _, _, ep1x⟩ := hX1 x hx1
      rcases Finset.mem_union.mp ht2 with hxW2 | hxP2
      · exact hD5a p1 hp1 x hxW2 ep1x
      · exact hD6 p1 hp1 x hxP2 ep1x

/-- Theorem 7: Every claw-free `H2` graph has at least 25 vertices. -/
theorem clawfree_bowtie_order_ge_25 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcov : ∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hnontri : ∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b))
    (hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    25 ≤ Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨_, ⟨z, hdegz⟩⟩ := clawfree_exists_deg3_and_deg4 hmin hcov hc4 hnontri hcf hnopow
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hza, hzb, hzc, hzd,
    eab, ecd, nac, nad, nbc, nbd, hallz⟩ := clawfree_deg4_bowtie hc4 hcf z hdegz
  let L : Finset V := {z, a, b, c, d}
  have hL_card : L.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hza.ne, hzb.ne, hzc.ne, hzd.ne]),
      Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  obtain ⟨Wa, Pa, Xa, _, _, _, hcard_a, hdisj_a, hWa, hPa, hXa⟩ :=
    clawfree_bowtie_branch hmin hc4 hcf hnopow hab hac had hza hzb hzc hzd eab nac nad hallz
  obtain ⟨Wb, Pb, Xb, _, _, _, hcard_b, hdisj_b, hWb, hPb, hXb⟩ :=
    clawfree_bowtie_branch hmin hc4 hcf hnopow hab.symm hbc hbd hzb hza hzc hzd eab.symm nbc nbd
      (fun w hw => by rcases hallz w hw with rfl | rfl | rfl | rfl <;> tauto)
  obtain ⟨Wc, Pc, Xc, _, _, _, hcard_c, hdisj_c, hWc, hPc, hXc⟩ :=
    clawfree_bowtie_branch hmin hc4 hcf hnopow hcd hac.symm hbc.symm hzc hzd hza hzb ecd
      (fun h => nac h.symm) (fun h => nbc h.symm)
      (fun w hw => by rcases hallz w hw with rfl | rfl | rfl | rfl <;> tauto)
  obtain ⟨Wd, Pd, Xd, _, _, _, hcard_d, hdisj_d, hWd, hPd, hXd⟩ :=
    clawfree_bowtie_branch hmin hc4 hcf hnopow hcd.symm had.symm hbd.symm hzd hzc hza hzb ecd.symm
      (fun h => nad h.symm) (fun h => nbd h.symm)
      (fun w hw => by rcases hallz w hw with rfl | rfl | rfl | rfl <;> tauto)
  let Ba : Finset V := Wa ∪ Pa ∪ Xa
  let Bb : Finset V := Wb ∪ Pb ∪ Xb
  let Bc : Finset V := Wc ∪ Pc ∪ Xc
  let Bd : Finset V := Wd ∪ Pd ∪ Xd
  have ha_notL : ∀ t ∈ Ba, t ∉ L := fun t ht htL => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_a t ht
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at htL
    rcases htL with rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hb_notL : ∀ t ∈ Bb, t ∉ L := fun t ht htL => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_b t ht
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at htL
    rcases htL with rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hc_notL : ∀ t ∈ Bc, t ∉ L := fun t ht htL => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_c t ht
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at htL
    rcases htL with rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hd_notL : ∀ t ∈ Bd, t ∉ L := fun t ht htL => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_d t ht
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at htL
    rcases htL with rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hLa : Disjoint L Ba := Finset.disjoint_right.mpr ha_notL
  have hLb : Disjoint L Bb := Finset.disjoint_right.mpr hb_notL
  have hLc : Disjoint L Bc := Finset.disjoint_right.mpr hc_notL
  have hLd : Disjoint L Bd := Finset.disjoint_right.mpr hd_notL
  have hab_disj : Disjoint Ba Bb :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow hab hza hzb L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun h => (h eab).elim) ha_notL hb_notL hWa hWb hPa hPb hXa hXb
  have hac_disj : Disjoint Ba Bc :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow hac hza hzc L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun _ => ⟨b, d, by simp [L], by simp [L], hzb.ne.symm, hab.symm, hbc,
        hzd.ne.symm, had.symm, hcd.symm, hbd, hzb, eab.symm, ecd, hzd.symm⟩)
      ha_notL hc_notL hWa hWc hPa hPc hXa hXc
  have had_disj : Disjoint Ba Bd :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow had hza hzd L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun _ => ⟨b, c, by simp [L], by simp [L], hzb.ne.symm, hab.symm, hbd,
        hzc.ne.symm, hac.symm, hcd, hbc, hzb, eab.symm, ecd.symm, hzc.symm⟩)
      ha_notL hd_notL hWa hWd hPa hPd hXa hXd
  have hbc_disj : Disjoint Bb Bc :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow hbc hzb hzc L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun _ => ⟨a, d, by simp [L], by simp [L], hza.ne.symm, hab, hac,
        hzd.ne.symm, hbd.symm, hcd.symm, had, hza, eab, ecd, hzd.symm⟩)
      hb_notL hc_notL hWb hWc hPb hPc hXb hXc
  have hbd_disj : Disjoint Bb Bd :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow hbd hzb hzd L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun _ => ⟨a, c, by simp [L], by simp [L], hza.ne.symm, hab, had,
        hzc.ne.symm, hbc.symm, hcd, hac, hza, eab, ecd.symm, hzc.symm⟩)
      hb_notL hd_notL hWb hWd hPb hPd hXb hXd
  have hcd_disj : Disjoint Bc Bd :=
    clawfree_bowtie_branches_disjoint hmin hc4 hcf hnopow hcd hzc hzd L
      (by simp [L]) (by simp [L]) (by simp [L])
      (fun h => (h ecd).elim) hc_notL hd_notL hWc hWd hPc hPd hXc hXd
  let S : Finset V := L ∪ Ba ∪ Bb ∪ Bc ∪ Bd
  have hS_card : S.card = 25 := by
    have hd1 : Disjoint (L ∪ Ba ∪ Bb ∪ Bc) Bd :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hLd, had_disj⟩, hbd_disj⟩, hcd_disj⟩
    have hd2 : Disjoint (L ∪ Ba ∪ Bb) Bc :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hLc, hac_disj⟩, hbc_disj⟩
    have hd3 : Disjoint (L ∪ Ba) Bb :=
      Finset.disjoint_union_left.mpr ⟨hLb, hab_disj⟩
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hLa]
    change L.card + (Wa ∪ Pa ∪ Xa).card + (Wb ∪ Pb ∪ Xb).card +
      (Wc ∪ Pc ∪ Xc).card + (Wd ∪ Pd ∪ Xd).card = 25
    rw [hL_card, hcard_a, hcard_b, hcard_c, hcard_d]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

end BowtieOrderBound

end W3ClawFreeLocal

namespace W3ClawFreeQuotient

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

/-- Main claw-free cactus quotient reduction: contracting connected components of the
triangle-edge subgraph `T` yields a simple quotient graph `Q` with `minDegree >= 3`,
a vertex of degree `>= 4`, exact order-edge identity `|V| + 3|W| = 4|E(Q)|`,
order bound `3|W| + 2 <= |V|` (and `3|W| + 4 <= |V|` when `|W|` is even),
no triangle with degree sum `< 12`, and no 4-cycle with degree sum `< 13`. -/
theorem exists_clawfree_cactus_quotient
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
    (hd4_ex : ∃ v : V, G.degree v = 4)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      (∃ B : W, 4 ≤ Q.degree B) ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      (3 * Fintype.card W + 2 ≤ Fintype.card V ∧
        (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V)) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
        12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄) := by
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
  -- For every component B, Q.degree B equals the number of degree-3 vertices in B.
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
  -- Bundle the component count facts for each B : W.
  have hB_info : ∀ B : W,
      Fintype.card ↥B + 3 = 2 * Q.degree B ∧
      3 ≤ Q.degree B ∧
      ((B.toSimpleGraph.cliqueFinset 3).card = Q.degree B - 2) ∧
      ((∃ x : ↥B, G.degree x.val = 4) → 4 ≤ Q.degree B) := by
    intro B
    obtain ⟨_, _, hp_eq, _, hcard_p, hp3, hp4⟩ :=
      component_counts hc4 hTdef hUdef hdeg hdeg3 hdeg4 hnopow B
    have hdeg_eq : Q.degree B = (Finset.univ.filter (fun x : ↥B => G.degree x.val = 3)).card :=
      hQ_deg B
    rw [hdeg_eq]
    refine ⟨hcard_p, hp3, by omega, hp4⟩
  -- Helper: given u != v in component B, extract r with 1 <= r <= Q.degree B - 2 and detours.
  have hcomp_detour : ∀ (B : W) (u v : V), u ∈ B.supp → v ∈ B.supp → u ≠ v →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Q.degree B - 2 ∧
        ∀ k : ℕ, k ≤ r →
          ∃ (M : List V) (hne : M ≠ []),
            M.length = r + 1 + k ∧
            M.head hne = u ∧
            M.getLast hne = v ∧
            M.Nodup ∧
            M.IsChain G.Adj ∧
            (∀ x ∈ M, x ∈ B.supp) := by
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
          have hx' : x.val ∈ s := (Finset.mem_filter.mp hx).2
          have hy' : y.val ∈ s := (Finset.mem_filter.mp hy).2
          exact hcl.1 hx' hy' (fun h => hxy (Subtype.ext h))
        · have hcard_lift : (lift s).card = s.card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx; exact (Finset.mem_filter.mp hx).2
            · intro x1 _ x2 _ h; exact Subtype.ext h
            · intro y hy
              have hyB : y ∈ B.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
                exact SimpleGraph.ConnectedComponent.eq.mpr (hsrch y hy).symm
              exact ⟨⟨y, hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
          rw [hcard_lift, hcl.2]
      · intro s1 hs1 s2 hs2 heq
        ext y
        constructor
        · intro hy
          have hyB : y ∈ B.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hSprop s1 hs1).2 y hy).symm
          have hmem1 : (⟨y, hyB⟩ : ↥B) ∈ lift s1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [heq] at hmem1
          exact (Finset.mem_filter.mp hmem1).2
        · intro hy
          have hyB : y ∈ B.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hSprop s2 hs2).2 y hy).symm
          have hmem2 : (⟨y, hyB⟩ : ↥B) ∈ lift s2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [← heq] at hmem2
          exact (Finset.mem_filter.mp hmem2).2
    have hr_le_deg : r ≤ Q.degree B - 2 := by
      have htri_eq := (hB_info B).2.2.1
      omega
    refine ⟨r, hr_pos, hr_le_deg, ?_⟩
    intro k hk
    obtain ⟨M, hne, hlen, hh, hl, hnd, hch, hrch⟩ := hexp k hk
    refine ⟨M, hne, hlen, hh, hl, hnd, hch, ?_⟩
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff B u).1 huB]
    exact SimpleGraph.ConnectedComponent.eq.mpr (hrch x hx).symm
  -- Helper: two U-edges leaving a component to distinct components B1 != B2 have distinct endpoints.
  have hports_ne : ∀ {B₁ B₂ : W} {x₁ x₂ y₁ y₂ : V},
      B₁ ≠ B₂ → y₁ ∈ B₁.supp → y₂ ∈ B₂.supp → U.Adj x₁ y₁ → U.Adj x₂ y₂ → x₁ ≠ x₂ := by
    intro B₁ B₂ x₁ x₂ y₁ y₂ hBne hy₁ hy₂ hU₁ hU₂ hxeq
    subst hxeq
    have hy_eq : y₁ = y₂ := hU_func x₁ y₁ y₂ hU₁ hU₂
    subst hy_eq
    exact hBne (((SimpleGraph.ConnectedComponent.mem_supp_iff B₁ y₁).1 hy₁).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff B₂ y₁).1 hy₂))
  -- Now prove all 6 required properties of (W, Q)!
  have hmin : 3 ≤ Q.minDegree :=
    Q.le_minDegree_of_forall_le_degree 3 (fun B => (hB_info B).2.1)
  have hex4 : ∃ B : W, 4 ≤ Q.degree B := by
    obtain ⟨v4, hv4⟩ := hd4_ex
    let B : W := T.connectedComponentMk v4
    refine ⟨B, (hB_info B).2.2.2 ⟨⟨v4, (SimpleGraph.ConnectedComponent.mem_supp_iff B v4).2 rfl⟩, hv4⟩⟩
  have hsum_V : ∑ B : W, Fintype.card ↥B = Fintype.card V := by
    let e : V ≃ Σ B : W, ↥B :=
      { toFun := fun v =>
          ⟨T.connectedComponentMk v,
            ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ v).2 rfl⟩⟩
        invFun := fun p => p.2.val
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨B, ⟨v, hv⟩⟩
          have hB : T.connectedComponentMk v = B :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff B v).1 hv
          subst hB
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have horder_edge : Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card := by
    have hsum1 : ∑ B : W, (Fintype.card ↥B + 3) = ∑ B : W, (2 * Q.degree B) :=
      Finset.sum_congr rfl (fun B _ => (hB_info B).1)
    rw [Finset.sum_add_distrib, hsum_V, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Finset.mul_sum, Q.sum_degrees_eq_twice_card_edges] at hsum1
    omega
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
    rintro ⟨k, hk⟩
    omega
  have htri_Q : ∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
      12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ := by
    intro B₁ B₂ B₃ h12 h23 h31
    obtain ⟨hB12, x12, y21, hx12, hy21, hU12⟩ := h12
    obtain ⟨hB23, x23, y32, hx23, hy32, hU23⟩ := h23
    obtain ⟨hB31, x31, y13, hx31, hy13, hU31⟩ := h31
    have hne1 : y13 ≠ x12 := hports_ne hB23.symm hx31 hy21 hU31.symm hU12
    have hne2 : y21 ≠ x23 := hports_ne hB31.symm hx12 hy32 hU12.symm hU23
    have hne3 : y32 ≠ x31 := hports_ne hB12.symm hx23 hy13 hU23.symm hU31
    obtain ⟨r1, hr1_pos, hr1_le, hexp1⟩ := hcomp_detour B₁ y13 x12 hy13 hx12 hne1
    obtain ⟨r2, hr2_pos, hr2_le, hexp2⟩ := hcomp_detour B₂ y21 x23 hy21 hx23 hne2
    obtain ⟨r3, hr3_pos, hr3_le, hexp3⟩ := hcomp_detour B₃ y32 x31 hy32 hx31 hne3
    have hD_ge6 : 6 ≤ r1 + r2 + r3 := by
      by_contra hlt
      let delta := 5 - (r1 + r2 + r3)
      let k1 := min delta r1
      let k2 := min (delta - k1) r2
      let k3 := delta - k1 - k2
      have hk1 : k1 ≤ r1 := Nat.min_le_right _ _
      have hk2 : k2 ≤ r2 := Nat.min_le_right _ _
      have hk3 : k3 ≤ r3 := by omega
      have hksum : k1 + k2 + k3 = delta := by omega
      obtain ⟨M1, hneM1, hlen1, hh1, hl1, hnd1, hch1, hB1⟩ := hexp1 k1 hk1
      obtain ⟨M2, hneM2, hlen2, hh2, hl2, hnd2, hch2, hB2⟩ := hexp2 k2 hk2
      obtain ⟨M3, hneM3, hlen3, hh3, hl3, hnd3, hch3, hB3⟩ := hexp3 k3 hk3
      have hdisj : ∀ {A C : W}, A ≠ C → ∀ x, x ∈ A.supp → x ∉ C.supp := by
        intro A C hAC x hxA hxC
        exact hAC (((SimpleGraph.ConnectedComponent.mem_supp_iff A x).1 hxA).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).1 hxC))
      let M12 := M1 ++ M2
      let M := M12 ++ M3
      have hne12 : M12 ≠ [] := List.append_ne_nil_of_left_ne_nil hneM1 _
      have hneM : M ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
      have hlenM : M.length = 8 := by
        simp only [M, M12, List.length_append, hlen1, hlen2, hlen3]
        omega
      have hnd12 : M12.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd1, hnd2, fun x hx1 y hy2 hxy => ?_⟩
        subst hxy
        exact hdisj hB12 x (hB1 x hx1) (hB2 x hy2)
      have hndM : M.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd12, hnd3, fun x hx12 y hy3 hxy => ?_⟩
        subst hxy
        rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact hdisj hB31.symm x (hB1 x hx1) (hB3 x hy3)
        · exact hdisj hB23 x (hB2 x hx2) (hB3 x hy3)
      have hch12 : M12.IsChain G.Adj := by
        refine append_chain_list hneM1 hneM2 hch1 hch2 ?_
        rw [hl1, hh2]; exact hU12.1
      have hchM : M.IsChain G.Adj := by
        refine append_chain_list hne12 hneM3 hch12 hch3 ?_
        rw [List.getLast_append_of_ne_nil _ hneM2, hl2, hh3]; exact hU23.1
      have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
        rw [List.getLast_append_of_ne_nil _ hneM3, List.head_append_of_ne_nil hne12,
          List.head_append_of_ne_nil hneM1, hl3, hh1]
        exact hU31.1
      obtain ⟨w, c, hc, hclen⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
      exact hnopow ⟨3, w, c, by omega, hc, by norm_num; omega⟩
    have hd1 := (hB_info B₁).2.1
    have hd2 := (hB_info B₂).2.1
    have hd3 := (hB_info B₃).2.1
    omega
  have hc4_Q : ∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
      Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
      13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄ := by
    intro B₁ B₂ B₃ B₄ hB13 hB24 h12 h23 h34 h41
    obtain ⟨hB12, x12, y21, hx12, hy21, hU12⟩ := h12
    obtain ⟨hB23, x23, y32, hx23, hy32, hU23⟩ := h23
    obtain ⟨hB34, x34, y43, hx34, hy43, hU34⟩ := h34
    obtain ⟨hB41, x41, y14, hx41, hy14, hU41⟩ := h41
    have hne1 : y14 ≠ x12 := hports_ne hB24.symm hx41 hy21 hU41.symm hU12
    have hne2 : y21 ≠ x23 := hports_ne hB13 hx12 hy32 hU12.symm hU23
    have hne3 : y32 ≠ x34 := hports_ne hB24 hx23 hy43 hU23.symm hU34
    have hne4 : y43 ≠ x41 := hports_ne hB13.symm hx34 hy14 hU34.symm hU41
    obtain ⟨r1, hr1_pos, hr1_le, hexp1⟩ := hcomp_detour B₁ y14 x12 hy14 hx12 hne1
    obtain ⟨r2, hr2_pos, hr2_le, hexp2⟩ := hcomp_detour B₂ y21 x23 hy21 hx23 hne2
    obtain ⟨r3, hr3_pos, hr3_le, hexp3⟩ := hcomp_detour B₃ y32 x34 hy32 hx34 hne3
    obtain ⟨r4, hr4_pos, hr4_le, hexp4⟩ := hcomp_detour B₄ y43 x41 hy43 hx41 hne4
    have hD_ge5 : 5 ≤ r1 + r2 + r3 + r4 := by
      by_contra hlt
      obtain ⟨M1, hneM1, hlen1, hh1, hl1, hnd1, hch1, hB1⟩ := hexp1 0 (Nat.zero_le r1)
      obtain ⟨M2, hneM2, hlen2, hh2, hl2, hnd2, hch2, hB2⟩ := hexp2 0 (Nat.zero_le r2)
      obtain ⟨M3, hneM3, hlen3, hh3, hl3, hnd3, hch3, hB3⟩ := hexp3 0 (Nat.zero_le r3)
      obtain ⟨M4, hneM4, hlen4, hh4, hl4, hnd4, hch4, hB4⟩ := hexp4 0 (Nat.zero_le r4)
      have hdisj : ∀ {A C : W}, A ≠ C → ∀ x, x ∈ A.supp → x ∉ C.supp := by
        intro A C hAC x hxA hxC
        exact hAC (((SimpleGraph.ConnectedComponent.mem_supp_iff A x).1 hxA).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).1 hxC))
      let M12 := M1 ++ M2
      let M123 := M12 ++ M3
      let M := M123 ++ M4
      have hne12 : M12 ≠ [] := List.append_ne_nil_of_left_ne_nil hneM1 _
      have hne123 : M123 ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
      have hneM : M ≠ [] := List.append_ne_nil_of_left_ne_nil hne123 _
      have hlenM : M.length = 8 := by
        simp only [M, M123, M12, List.length_append, hlen1, hlen2, hlen3, hlen4]
        omega
      have hnd12 : M12.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd1, hnd2, fun x hx1 y hy2 hxy => ?_⟩
        subst hxy
        exact hdisj hB12 x (hB1 x hx1) (hB2 x hy2)
      have hnd123 : M123.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd12, hnd3, fun x hx12 y hy3 hxy => ?_⟩
        subst hxy
        rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact hdisj hB13 x (hB1 x hx1) (hB3 x hy3)
        · exact hdisj hB23 x (hB2 x hx2) (hB3 x hy3)
      have hndM : M.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd123, hnd4, fun x hx123 y hy4 hxy => ?_⟩
        subst hxy
        rcases List.mem_append.mp hx123 with hx12 | hx3
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · exact hdisj hB41.symm x (hB1 x hx1) (hB4 x hy4)
          · exact hdisj hB24 x (hB2 x hx2) (hB4 x hy4)
        · exact hdisj hB34 x (hB3 x hx3) (hB4 x hy4)
      have hch12 : M12.IsChain G.Adj := by
        refine append_chain_list hneM1 hneM2 hch1 hch2 ?_
        rw [hl1, hh2]; exact hU12.1
      have hch123 : M123.IsChain G.Adj := by
        refine append_chain_list hne12 hneM3 hch12 hch3 ?_
        rw [List.getLast_append_of_ne_nil _ hneM2, hl2, hh3]; exact hU23.1
      have hchM : M.IsChain G.Adj := by
        refine append_chain_list hne123 hneM4 hch123 hch4 ?_
        rw [List.getLast_append_of_ne_nil _ hneM3, hl3, hh4]; exact hU34.1
      have hwrap : G.Adj (M.getLast hneM) (M.head hneM) := by
        rw [List.getLast_append_of_ne_nil _ hneM4, List.head_append_of_ne_nil hne123,
          List.head_append_of_ne_nil hne12, List.head_append_of_ne_nil hneM1, hl4, hh1]
        exact hU41.1
      obtain ⟨w, c, hc, hclen⟩ := cycle_of_chain_list M hneM (by omega) hndM hchM hwrap
      exact hnopow ⟨3, w, c, by omega, hc, by norm_num; omega⟩
    have hd1 := (hB_info B₁).2.1
    have hd2 := (hB_info B₂).2.1
    have hd3 := (hB_info B₃).2.1
    have hd4 := (hB_info B₄).2.1
    omega
  exact ⟨W, inferInstance, Q, inferInstance,
    hmin, hex4, horder_edge, ⟨hcard_ge, hcard_even⟩, htri_Q, hc4_Q⟩

end W3ClawFreeQuotient

/-
Triangle-parity theory and complete claw-free elimination for `Erdos64.erdos_64.R6.H1`:
1. Cycle vertex injectivity and 2-step chord shortcutting (`cycle_shortcut_of_chord`).
2. Vertex-disjointness of triangles and independent external neighbors in cubic C4-free graphs.
3. Fixed-point-free involution proof that EVERY `(2^k + 1)`-cycle (`2 ≤ k`) visits an ODD
   number of triangle-free vertices (`r6_pow2_plus1_odd_trifree`).
4. Complete elimination of claw-free cubic graphs in `R6.H1` (`r6_not_claw_free`).
5. Explicit triangle-to-triangle-free interface (`r6_tri_trifree_interface`) and
   adjacent-triangle external separation (`r6_adj_tri_separated`).
-/

namespace R6Triangles

open SimpleGraph Finset
open scoped Classical

/-- Element `m` of `p.support` equals `p.getVert m`. -/
theorem walk_getElem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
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
theorem exists_walk_of_chain {V : Type*} {G : SimpleGraph V} :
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
theorem exists_cycle_of_nodup_ring {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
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
theorem cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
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
theorem cycle_adj_mod {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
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

/-- Shortcut lemma: if a simple cycle `c` of length `L ≥ 4` has a chord between `c.getVert i`
and `c.getVert ((i + 2) % L)`, then `G` contains a simple cycle of length `L - 1`. -/
theorem cycle_shortcut_of_chord {V : Type*} {G : SimpleGraph V} {w : V} (c : G.Walk w w)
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
theorem even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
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

/-- In a cubic `C4`-free graph, every vertex lies in at most one triangle. -/
theorem r6_triangle_unique_at {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    {a b c d e : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hae : G.Adj a e) (hde : G.Adj d e) :
    (d = b ∧ e = c) ∨ (d = c ∧ e = b) := by
  have hcard3 : (G.neighborFinset a).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg a]
  by_cases hdb : d = b
  · subst hdb
    by_cases hec : e = c
    · exact Or.inl ⟨rfl, hec⟩
    · exfalso
      exact hec (hC4 a d e c had.ne hae hde hac hbc)
  · by_cases hdc : d = c
    · subst hdc
      by_cases heb : e = b
      · exact Or.inr ⟨rfl, heb⟩
      · exfalso
        exact heb (hC4 a d e b had.ne hae hde hab hbc.symm)
    · exfalso
      have hsub : ({b, c, d} : Finset V) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset ..).mpr ‹_›
      have h3 : ({b, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc.ne, Ne.symm hdb]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hdc]), Finset.card_singleton]
      have heq : ({b, c, d} : Finset V) = G.neighborFinset a :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have he_mem : e ∈ ({b, c, d} : Finset V) := heq ▸ (G.mem_neighborFinset a e).mpr hae
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · exact hdc (hC4 a e d c hae.ne had hde.symm hac hbc)
      · exact hdb (hC4 a e d b hae.ne had hde.symm hab hbc.symm)
      · exact hde.ne rfl

/-- In a cubic `C4`-free graph, every triangle `{a, b, c}` has unique external neighbors
`a', b', c'` which are distinct, disjoint from `{a, b, c}`, and pairwise non-adjacent. -/
theorem r6_tri_ext_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ a' b' c' : V,
      G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
      a' ≠ b ∧ a' ≠ c ∧ b' ≠ a ∧ b' ≠ c ∧ c' ≠ a ∧ c' ≠ b ∧
      a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      ¬ G.Adj a' b' ∧ ¬ G.Adj a' c' ∧ ¬ G.Adj b' c' ∧
      (∀ z, G.Adj a z → z = b ∨ z = c ∨ z = a') ∧
      (∀ z, G.Adj b z → z = a ∨ z = c ∨ z = b') ∧
      (∀ z, G.Adj c z → z = a ∨ z = b ∨ z = c') ∧
      (∀ w, G.Adj a w → ¬ G.Adj a' w) := by
  have ext_of : ∀ x y z : V, G.Adj x y → G.Adj x z → y ≠ z →
      ∃ x' : V, G.Adj x x' ∧ x' ≠ y ∧ x' ≠ z ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = x' := by
    intro x y z hxy hxz hyz
    have hcard : (((G.neighborFinset x).erase y).erase z).card = 1 := by
      have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      have hz : z ∈ (G.neighborFinset x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, (G.mem_neighborFinset x z).mpr hxz⟩
      rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy, G.card_neighborFinset_eq_degree, hdeg x]
    obtain ⟨x', hx'eq⟩ := Finset.card_eq_one.mp hcard
    have hx'mem : x' ∈ ((G.neighborFinset x).erase y).erase z := by rw [hx'eq]; exact Finset.mem_singleton_self x'
    have hx'z : x' ≠ z := (Finset.mem_erase.mp hx'mem).1
    have hx'y : x' ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx'mem)).1
    have hxx' : G.Adj x x' := (G.mem_neighborFinset x x').mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'mem))
    refine ⟨x', hxx', hx'y, hx'z, fun w hxw => ?_⟩
    by_cases hwy : w = y
    · exact Or.inl hwy
    · by_cases hwz : w = z
      · exact Or.inr (Or.inl hwz)
      · right; right
        have hmem : w ∈ ({x'} : Finset V) := by
          rw [← hx'eq]
          exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, (G.mem_neighborFinset x w).mpr hxw⟩⟩
        exact Finset.mem_singleton.mp hmem
  obtain ⟨a', haa', ha'b, ha'c, hNa⟩ := ext_of a b c hab hca.symm hbc.ne
  obtain ⟨b', hbb', hb'a, hb'c, hNb⟩ := ext_of b a c hab.symm hbc hca.ne.symm
  obtain ⟨c', hcc', hc'a, hc'b, hNc⟩ := ext_of c a b hca hbc.symm hab.ne
  have ha'b' : a' ≠ b' := fun h => by subst h; exact ha'c (hC4 a b a' c hab.ne haa' hbb' hca.symm hbc)
  have ha'c' : a' ≠ c' := fun h => by subst h; exact ha'b (hC4 a c a' b hca.ne.symm haa' hcc' hab hbc.symm)
  have hb'c' : b' ≠ c' := fun h => by subst h; exact hb'a (hC4 b c b' a hbc.ne hbb' hcc' hab.symm hca)
  have hna'b' : ¬ G.Adj a' b' := fun h =>
    hb'a (hC4 a' b a b' ha'b haa'.symm hab.symm h hbb').symm
  have hna'c' : ¬ G.Adj a' c' := fun h =>
    hc'a (hC4 a' c a c' ha'c haa'.symm hca h hcc').symm
  have hnb'c' : ¬ G.Adj b' c' := fun h =>
    hc'b (hC4 b' c b c' hb'c hbb'.symm hbc.symm h hcc').symm
  have hno_com : ∀ w, G.Adj a w → ¬ G.Adj a' w := by
    intro w haw ha'w
    rcases hNa w haw with hwb | hwc | hwa'
    · subst hwb; exact ha'c (hC4 a w a' c hab.ne haa' ha'w.symm hca.symm hbc)
    · subst hwc; exact ha'b (hC4 a w a' b hca.ne.symm haa' ha'w.symm hab hbc.symm)
    · subst hwa'; exact ha'w.ne rfl
  exact ⟨a', b', c', haa', hbb', hcc', ha'b, ha'c, hb'a, hb'c, hc'a, hc'b,
    ha'b', ha'c', hb'c', hna'b', hna'c', hnb'c', hNa, hNb, hNc, hno_com⟩

/-- Triangle-Parity Theorem: in a cubic `C4`-free graph avoiding all `2^k`-cycles (`2 ≤ k`),
EVERY simple cycle of length `2^k + 1` (`2 ≤ k`) visits an ODD number of triangle-free vertices
(hence at least one triangle-free vertex!). -/
theorem r6_pow2_plus1_odd_trifree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (noDyadic : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {k : ℕ} (hk : 2 ≤ k) {w : V} (c : G.Walk w w) (hc : c.IsCycle) (hclen : c.length = 2 ^ k + 1) :
    Odd (Finset.univ.filter (fun i : Fin c.length =>
      ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)).card := by
  have hL5 : 5 ≤ c.length := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hno_chord : ∀ i : ℕ, i < c.length → ¬ G.Adj (c.getVert i) (c.getVert ((i + 2) % c.length)) := by
    intro i hi hch
    obtain ⟨u, c', hc', hlen'⟩ := cycle_shortcut_of_chord c hc (by omega) i hi hch
    exact noDyadic ⟨k, u, c', hk, hc', by omega⟩
  let inTri : Fin c.length → Prop := fun i =>
    ∃ x y, G.Adj (c.getVert i.val) x ∧ G.Adj (c.getVert i.val) y ∧ G.Adj x y
  let S : Finset (Fin c.length) := Finset.univ.filter inTri
  let U : Finset (Fin c.length) := Finset.univ.filter (fun i =>
    ∀ x y, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)
  have hSU_card : S.card + U.card = c.length := by
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun i hiS hiU => by
      obtain ⟨x, y, h1, h2, h3⟩ := (Finset.mem_filter.mp hiS).2
      exact (Finset.mem_filter.mp hiU).2 x y h1 h2 h3
    have hunion : S ∪ U = Finset.univ := by
      ext i; simp only [S, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, inTri]
      by_cases h : ∃ x y, G.Adj (c.getVert i.val) x ∧ G.Adj (c.getVert i.val) y ∧ G.Adj x y
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let nxt : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let prv : Fin c.length → Fin c.length := fun i => ⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin c.length, prv (nxt i) = i := fun i => by
    ext; change ((i.val + 1) % c.length + c.length - 1) % c.length = i.val
    have hi := i.isLt
    by_cases h : i.val + 1 < c.length
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + 1 + c.length - 1 = i.val + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = c.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hprv_nxt : ∀ i : Fin c.length, nxt (prv i) = i := fun i => by
    ext; change ((i.val + c.length - 1) % c.length + 1) % c.length = i.val
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)]
      have hsum : c.length - 1 + 1 = c.length := by omega
      rw [hsum, Nat.mod_self]
    · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
        have h1 : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hadj_nxt : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (nxt i).val) := fun i => by
    have h := cycle_adj_mod c (by omega) i.val
    rwa [Nat.mod_eq_of_lt i.isLt] at h
  have hadj_prv : ∀ i : Fin c.length, G.Adj (c.getVert i.val) (c.getVert (prv i).val) := fun i => by
    have h := hadj_nxt (prv i)
    rw [hprv_nxt i] at h
    exact h.symm
  have hprv_ne_nxt : ∀ i : Fin c.length, c.getVert (prv i).val ≠ c.getVert (nxt i).val := fun i h => by
    have h1 := cycle_getVert_inj c hc (prv i).isLt (nxt i).isLt h
    have hi := i.isLt
    change (i.val + c.length - 1) % c.length = (i.val + 1) % c.length at h1
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hl : i.val + 1 = c.length
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hl, Nat.mod_self] at h1; omega
      · have hmod : (i.val + c.length - 1) % c.length = i.val - 1 := by
          have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hno_prv_nxt : ∀ i : Fin c.length, ¬ G.Adj (c.getVert (prv i).val) (c.getVert (nxt i).val) := by
    intro i hadj
    have h2 : ((prv i).val + 2) % c.length = (nxt i).val := by
      have h1 : nxt (nxt (prv i)) = nxt i := congrArg nxt (hprv_nxt i)
      have hval : (((prv i).val + 1) % c.length + 1) % c.length = (nxt i).val := congrArg Fin.val h1
      have hadd : (((prv i).val + 1) % c.length + 1) % c.length = ((prv i).val + 2) % c.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact hadd.symm.trans hval
    rw [← h2] at hadj
    exact hno_chord (prv i).val (prv i).isLt hadj
  have htri_edge : ∀ i ∈ S,
      (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z) ↔
      ¬ (∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z) := by
    intro i hiS
    obtain ⟨x, y, hix, hiy, hxy⟩ := (Finset.mem_filter.mp hiS).2
    obtain ⟨a', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNa, _, _, hno_com⟩ :=
      r6_tri_ext_neighbors hdeg hC4 hix hxy hiy.symm
    have hnxt_or := hNa _ (hadj_nxt i)
    have hprv_or := hNa _ (hadj_prv i)
    constructor
    · rintro ⟨z, hiz, hnz⟩ ⟨z', hiz', hpz'⟩
      have hnxt_ne : c.getVert (nxt i).val ≠ a' := fun h => hno_com z hiz (h ▸ hnz)
      have hprv_ne : c.getVert (prv i).val ≠ a' := fun h => hno_com z' hiz' (h ▸ hpz')
      rcases hnxt_or with hn1 | hn2 | hn3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hprv_ne_nxt i (hp1.trans hn1.symm)
        · exact hno_prv_nxt i (hp2 ▸ hn1 ▸ hxy.symm)
        · exact hprv_ne hp3
      · rcases hprv_or with hp1 | hp2 | hp3
        · exact hno_prv_nxt i (hp1 ▸ hn2 ▸ hxy)
        · exact hprv_ne_nxt i (hp2.trans hn2.symm)
        · exact hprv_ne hp3
      · exact hnxt_ne hn3
    · intro hnot_prv
      have hprv_eq : c.getVert (prv i).val = a' := by
        rcases hprv_or with hp1 | hp2 | hp3
        · exact (hnot_prv ⟨y, hiy, hp1 ▸ hxy⟩).elim
        · exact (hnot_prv ⟨x, hix, hp2 ▸ hxy.symm⟩).elim
        · exact hp3
      rcases hnxt_or with hn1 | hn2 | hn3
      · exact ⟨y, hiy, hn1 ▸ hxy⟩
      · exact ⟨x, hix, hn2 ▸ hxy.symm⟩
      · exact (hprv_ne_nxt i (hprv_eq.trans hn3.symm)).elim
  let σ : Fin c.length → Fin c.length := fun i =>
    if ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z then nxt i else prv i
  have hS_even : Even S.card := by
    apply even_card_of_fpf_involution S σ
    · intro i hiS
      dsimp only [σ]
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · rw [if_pos h]
        obtain ⟨z, hiz, hnz⟩ := h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_nxt i).symm, hnz, hiz⟩
      · rw [if_neg h]
        have hp : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z := by
          by_contra hnp; exact h ((htri_edge i hiS).mpr hnp)
        obtain ⟨z, hiz, hpz⟩ := hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_prv i).symm, hpz, hiz⟩
    · intro i hiS
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · have hσi : σ i = nxt i := by dsimp only [σ]; exact if_pos h
        rw [hσi]
        have hnxtS : nxt i ∈ S := by
          obtain ⟨z, hiz, hnz⟩ := h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.getVert i.val, z, (hadj_nxt i).symm, hnz, hiz⟩
        have hprv_at_nxt : ∃ z, G.Adj (c.getVert (nxt i).val) z ∧ G.Adj (c.getVert (prv (nxt i)).val) z := by
          rw [hnxt_prv i]; obtain ⟨z, hiz, hnz⟩ := h; exact ⟨z, hnz, hiz⟩
        have hnot_nxt2 : ¬ ∃ z, G.Adj (c.getVert (nxt i).val) z ∧ G.Adj (c.getVert (nxt (nxt i)).val) z :=
          fun h2 => (htri_edge (nxt i) hnxtS).mp h2 hprv_at_nxt
        dsimp only [σ]; rw [if_neg hnot_nxt2, hnxt_prv i]
      · have hσi : σ i = prv i := by dsimp only [σ]; exact if_neg h
        rw [hσi]
        have hp : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (prv i).val) z := by
          by_contra hnp; exact h ((htri_edge i hiS).mpr hnp)
        have hnxt_at_prv : ∃ z, G.Adj (c.getVert (prv i).val) z ∧ G.Adj (c.getVert (nxt (prv i)).val) z := by
          rw [hprv_nxt i]; obtain ⟨z, hiz, hpz⟩ := hp; exact ⟨z, hpz, hiz⟩
        dsimp only [σ]; rw [if_pos hnxt_at_prv, hprv_nxt i]
    · intro i _
      dsimp only [σ]
      by_cases h : ∃ z, G.Adj (c.getVert i.val) z ∧ G.Adj (c.getVert (nxt i).val) z
      · rw [if_pos h]
        intro heq; exact (hadj_nxt i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
      · rw [if_neg h]
        intro heq; exact (hadj_prv i).ne (congrArg (fun j : Fin c.length => c.getVert j.val) heq).symm
  obtain ⟨m, hm⟩ := hS_even
  have hev_pow : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨r, hr⟩ := hev_pow
  change Odd U.card
  exact ⟨r - m, by omega⟩

/-- Whenever an `R6.H1` graph contains a triangle, connectedness + `r6_not_claw_free` yields
a triangle `{a, b, c}` adjacent to a triangle-free vertex `u`. -/
theorem r6_tri_trifree_interface {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hntri : ∃ v₀ : V, ∀ x y, G.Adj v₀ x → G.Adj v₀ y → ¬ G.Adj x y) :
    ∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
      (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y) := by
  obtain ⟨a₀, b₀, c₀, h1, h2, h3⟩ := htri
  obtain ⟨v₀, hv₀⟩ := hntri
  obtain ⟨p⟩ := hconn a₀ v₀
  have aux : ∀ {s t : V} (q : G.Walk s t),
      (∃ x y, G.Adj s x ∧ G.Adj s y ∧ G.Adj x y) →
      (∀ x y, G.Adj t x → G.Adj t y → ¬ G.Adj x y) →
      ∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
        (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y) := by
    intro s t q hs ht
    induction q with
    | nil =>
      obtain ⟨x, y, h1, h2, h3⟩ := hs
      exact (ht x y h1 h2 h3).elim
    | @cons s w t hsw rest ih =>
      by_cases hw : ∃ x y, G.Adj w x ∧ G.Adj w y ∧ G.Adj x y
      · exact ih hw ht
      · push Not at hw
        obtain ⟨x, y, hsx, hsy, hxy⟩ := hs
        exact ⟨s, x, y, w, hsx, hxy, hsy.symm, hsw, hw⟩
  exact aux p ⟨b₀, c₀, h1, h3.symm, h2⟩ hv₀

/-- Adjacent-Triangle External Separation: if two vertex-disjoint triangles `{a, b, c}` and
`{d, e, f}` are joined by edge `a ~ d` in a `C4, C8`-free cubic graph, then the remaining
external neighbors `b', e'` have NO cross-edge and (when `b' ≠ e'`) NO common neighbor. -/
theorem r6_adj_tri_separated {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (noC8 : ∀ (w : V) (cy : G.Walk w w), cy.IsCycle → cy.length ≠ 8)
    {a b c d e f : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfd : G.Adj f d) (had : G.Adj a d)
    (hdb : d ≠ b) (hdc : d ≠ c) :
    ∀ b' e' : V, G.Adj b b' → b' ≠ a → b' ≠ c → G.Adj e e' → e' ≠ d → e' ≠ f →
      ¬ G.Adj b' e' ∧ (b' ≠ e' → ∀ z : V, G.Adj b' z → ¬ G.Adj e' z) := by
  obtain ⟨a', b1, c1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNa, hNb, hNc, hno_com_a⟩ :=
    r6_tri_ext_neighbors hdeg hC4 hab hbc hca
  have hd_eq : d = a' := by
    rcases hNa d had with rfl | rfl | rfl
    · exact (hdb rfl).elim
    · exact (hdc rfl).elim
    · rfl
  have hbe : b ≠ e := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hde)
  have hbf : b ≠ f := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hfd.symm)
  have hce : c ≠ e := fun h => by subst h; exact hno_com_a c hca.symm (hd_eq ▸ hde)
  have hcf : c ≠ f := fun h => by subst h; exact hno_com_a c hca.symm (hd_eq ▸ hfd.symm)
  have hae : a ≠ e := fun h => by
    subst h
    rcases r6_triangle_unique_at hdeg hC4 hab hca.symm hbc had hef hfd.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdb rfl
    · exact hdc rfl
  have haf : a ≠ f := fun h => by
    subst h
    rcases r6_triangle_unique_at hdeg hC4 hab hca.symm hbc had hef.symm hde with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdb rfl
    · exact hdc rfl
  obtain ⟨d', e1, f1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNd, hNe, _, hno_com_d⟩ :=
    r6_tri_ext_neighbors hdeg hC4 hde hef hfd
  have ha_eq : a = d' := by
    rcases hNd a had.symm with rfl | rfl | rfl
    · exact (hae rfl).elim
    · exact (haf rfl).elim
    · rfl
  intro b' e' hbb' hb'a hb'c hee' he'd he'f
  have hb'd : b' ≠ d := fun h => by subst h; exact hno_com_a b hab (hd_eq ▸ hbb'.symm)
  have hb'e : b' ≠ e := fun h => by subst h; exact hdb (hC4 a b' b d hae hab hbb'.symm had hde.symm).symm
  have hb'f : b' ≠ f := fun h => by subst h; exact hdb (hC4 a b' b d haf hab hbb'.symm had hfd).symm
  have he'a : e' ≠ a := fun h => by subst h; exact hno_com_d e hde (ha_eq ▸ hee'.symm)
  have he'b : e' ≠ b := fun h => by subst h; exact hae (hC4 d e' e a hdb hde hee'.symm had.symm hab.symm).symm
  have he'c : e' ≠ c := fun h => by subst h; exact hae (hC4 d e' e a hdc hde hee'.symm had.symm hca).symm
  have hb'b : b' ≠ b := hbb'.ne.symm
  have he'e : e' ≠ e := hee'.ne.symm
  have hcb'_nadj : ¬ G.Adj c b' := fun h =>
    hb'a (hC4 b c b' a hbc.ne hbb' h hab.symm hca)
  have hfe'_nadj : ¬ G.Adj f e' := fun h =>
    he'd (hC4 e f e' d hef.ne hee' h hde.symm hfd)
  constructor
  · intro hb'e'_adj
    have hb'e' : b' ≠ e' := hb'e'_adj.ne
    have hnd : ([a, c, b, b', e', e, f, d] : List V).Nodup := by
      simp [hca.ne.symm, hab.ne, hb'a.symm, he'a.symm, hae, haf, had.ne,
        hbc.ne.symm, hb'c.symm, he'c.symm, hce, hcf, hdc.symm,
        hb'b.symm, he'b.symm, hbe, hbf, hdb.symm,
        hb'e', hb'e, hb'f, hb'd, he'e, he'f, he'd, hef.ne, hde.ne.symm, hfd.ne]
    obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G) (a := a) (rest := [c, b, b', e', e, f, d])
      (by simp) hnd (by simp [hca.symm])
      (fun i hi => by
        have hi6 : i < 6 := by simp only [List.length_cons, List.length_nil] at hi; omega
        interval_cases i <;> simp [hbc.symm, hbb', hb'e'_adj, hee'.symm, hef, hfd])
      (by simp [had.symm])
    exact noC8 w cy hcy (by simpa using hlen)
  · intro hb'e' z hzb' hze'
    have hzb : z ≠ b := fun h => by
      subst h
      rcases hNb e' hze'.symm with rfl | rfl | rfl
      · exact he'a rfl
      · exact he'c rfl
      · rcases hNb b' hbb' with rfl | rfl | rfl
        · exact hb'a rfl
        · exact hb'c rfl
        · exact hb'e' rfl
    have hza : z ≠ a := fun h => by
      subst h
      rcases hNa b' hzb'.symm with rfl | rfl | rfl
      · exact hb'b rfl
      · exact hb'c rfl
      · exact hb'd hd_eq.symm
    have hzc : z ≠ c := fun h => by subst h; exact hcb'_nadj hzb'.symm
    have hzd : z ≠ d := fun h => by
      subst h
      rcases hNd b' hzb'.symm with rfl | rfl | rfl
      · exact hb'e rfl
      · exact hb'f rfl
      · exact hb'a ha_eq.symm
    have hze : z ≠ e := fun h => by
      subst h
      rcases hNe b' hzb'.symm with rfl | rfl | rfl
      · exact hb'd rfl
      · exact hb'f rfl
      · rcases hNe e' hee' with rfl | rfl | rfl
        · exact he'd rfl
        · exact he'f rfl
        · exact hb'e' rfl
    have hzf : z ≠ f := fun h => by subst h; exact hfe'_nadj hze'.symm
    have hzb'_ne : z ≠ b' := hzb'.ne.symm
    have hze'_ne : z ≠ e' := hze'.ne.symm
    have hnd : ([a, b, b', z, e', e, f, d] : List V).Nodup := by
      simp [hab.ne, hb'a.symm, hza.symm, he'a.symm, hae, haf, had.ne,
        hb'b.symm, hzb.symm, he'b.symm, hbe, hbf, hdb.symm,
        hzb'_ne.symm, hb'e', hb'e, hb'f, hb'd, hze'_ne, hze, hzf, hzd,
        he'e, he'f, he'd, hef.ne, hde.ne.symm, hfd.ne]
    obtain ⟨w, cy, hcy, hlen⟩ := exists_cycle_of_nodup_ring (G := G) (a := a) (rest := [b, b', z, e', e, f, d])
      (by simp) hnd (by simp [hab])
      (fun i hi => by
        have hi6 : i < 6 := by simp only [List.length_cons, List.length_nil] at hi; omega
        interval_cases i <;> simp [hbb', hzb', hze'.symm, hee'.symm, hef, hfd])
      (by simp [had.symm])
    exact noC8 w cy hcy (by simpa using hlen)

end R6Triangles

namespace W3TriDensity
open SimpleGraph Finset
open scoped Classical

private theorem third {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    (h : G.IsNClique 3 T) {a b : V} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) :
    ∃ c, T = {a,b,c} ∧ G.Adj a c ∧ G.Adj b c := by
  have hb' : b ∈ T.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have one : ((T.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,h.card_eq]
  obtain ⟨c,hc⟩ := card_eq_one.mp one
  have eq : T = {a,b,c} := by
    calc T = insert a (T.erase a) := (insert_erase ha).symm
         _ = insert a (insert b ((T.erase a).erase b)) := by rw [insert_erase hb']
         _ = {a,b,c} := by rw [hc]
  have tr := is3Clique_triple_iff.mp (eq ▸ h)
  exact ⟨c,eq,tr.2⟩

theorem edge_disjoint_of_no_square {V : Type*} {G : SimpleGraph V} (h4 : ¬cycleGraph 4 ⊑ G) :
    G.EdgeDisjointTriangles := by
  classical
  intro S hs T ht st a ha b hb
  by_contra ab
  obtain ⟨u,su,au,bu⟩ := third (mem_cliqueSet_iff.mp hs) ha.1 hb.1 ab
  obtain ⟨v,tv,av,bv⟩ := third (mem_cliqueSet_iff.mp ht) ha.2 hb.2 ab
  have uv : u ≠ v := fun he => st (by rw [su,tv,he])
  exact h4 ((by
    have hc4w : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
      have hnd : ([a, u, b, v] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨au.ne, ab, av.ne⟩, ⟨bu.ne.symm, uv⟩, ⟨bv.ne, not_false⟩⟩
      exact W3ClawFreeLocal.exists_cycle_of_nodup_ring (a := a) (rest := [u, b, v]) (by simp) hnd
        (by simp [au]) (fun i hi => by
          have hi2 : i < 2 := by simp at hi; omega
          interval_cases i <;> simp [bu.symm, bv]) (by simp [av.symm])
    obtain ⟨w, c, hc, hlen⟩ := hc4w
    exact (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨w, c, hc, hlen⟩))

/-- Deleting one edge per triangle removes every cycle in a graph of circumference at most
three. The deleted edges and a spanning forest give the stated edge count. -/
theorem triangle_forest_edge_bound {V : Type*} [Fintype V] [Nonempty V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (h : ∀ n, 4 ≤ n → ¬cycleGraph n ⊑ T) :
    2*T.edgeFinset.card + 3 ≤ 3*Fintype.card V := by
  classical
  let triangles := T.cliqueFinset 3
  have tri (s : triangles) : T.IsNClique 3 s.val := mem_cliqueFinset_iff.mp s.property
  have select (s : triangles) : ∃ a b, a ∈ s.val ∧ b ∈ s.val ∧ a ≠ b := by
    apply one_lt_card_iff.mp
    rw [(tri s).card_eq]
    decide
  choose u v hu hv uv using select
  let B := triangles.attach.image (fun t => s(u t,v t))
  have inB (t : triangles) : s(u t,v t) ∈ B := mem_image.mpr ⟨t,mem_attach _ _,rfl⟩
  have subB : B ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact T.mem_edgeFinset.mpr ((tri t).isClique (hu t) (hv t) (uv t))
  let K := T.deleteEdges (B : Set (Sym2 V))
  have sub : K ≤ T := T.deleteEdges_le _
  have free : K.CliqueFree 3 := by
    intro s hs
    let t : triangles := ⟨s,mem_cliqueFinset_iff.mpr (hs.mono sub)⟩
    have edge : K.Adj (u t) (v t) := hs.isClique (hu t) (hv t) (uv t)
    exact (T.deleteEdges_adj.mp edge).2 (inB t)
  have tree : K.IsAcyclic := by
    apply isAcyclic_iff_free_cycleGraph.mpr
    intro n hn hc
    by_cases small : n=3
    · subst n
      exact (not_cliqueFree_iff_top_isContained 3).mpr (by
        change (⊤ : SimpleGraph (Fin 3)) ⊑ K
        rwa [← cycleGraph_three_eq_top]) free
    · exact h n (by omega) (hc.mono_right sub)
  obtain ⟨F,hf,_,ht⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show K ≤ ⊤ from le_top) tree
  have forest : K.edgeFinset.card ≤ F.edgeFinset.card := card_le_card (by simpa using hf)
  have spanning := ht.card_edgeFinset
  have remain : K.edgeFinset.card + B.card = T.edgeFinset.card := by
    dsimp only [K]
    rw [edgeFinset_deleteEdges,card_sdiff_add_card_eq_card subB]
  have budget : B.card ≤ triangles.card := (card_image_le).trans_eq card_attach
  have disj := (edge_disjoint_of_no_square (h 4 (by decide))).card_edgeFinset_le
  change 3*triangles.card ≤ T.edgeFinset.card at disj
  omega






/-- With only three neighbors, a vertex cannot have all three incident edges
in triangles unless there is a square. -/
theorem cubic_uncovered {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (noSquare : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a=b ∨ u=v)
    (x : V) (degree : G.degree x = 3) :
    ∃ a, G.Adj x a ∧ ¬∃ z, G.Adj x z ∧ G.Adj a z := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := card_eq_three.mp ((G.card_neighborFinset_eq_degree x).trans degree)
  have hx (y : V) : G.Adj x y ↔ y=a ∨ y=b ∨ y=c := by
    rw [← G.mem_neighborFinset x y,hN]
    simp
  have xa := (hx a).mpr (Or.inl rfl)
  have xb := (hx b).mpr (Or.inr (Or.inl rfl))
  have xc := (hx c).mpr (Or.inr (Or.inr rfl))
  by_contra! every
  obtain ⟨z,hxz,haz⟩ := every a xa
  obtain ⟨w,hxw,hw⟩ := every b xb
  obtain ⟨u,hxu,hu⟩ := every c xc
  have deg1 {i j k : V} (hi : G.Adj x i) (hk : G.Adj x k)
      (ij : G.Adj i j) (kj : G.Adj k j) (hj : G.Adj x j) : i = k :=
    (noSquare x i j k hi ij kj.symm hk.symm).resolve_left hj.ne
  rcases (hx z).mp hxz with rfl | rfl | rfl <;>
    rcases (hx w).mp hxw with rfl | rfl | rfl <;>
    rcases (hx u).mp hxu with rfl | rfl | rfl <;>
    first | exact haz.ne rfl | exact hw.ne rfl | exact hu.ne rfl |
      grind [SimpleGraph.adj_symm, SimpleGraph.loopless]

/-- Separate the graph edges that lie in triangles from the remaining edges
and sum the degree inequalities. The only local obstruction to
4 + degree_T(v) ≤ 2 degree_G(v) has degree three in both graphs. -/
theorem uncovered_count {V : Type*} [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (tri : ∀ x y, T.Adj x y ↔ G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z)
    (minimum : 3 ≤ G.minDegree)
    (noSquare : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a=b ∨ u=v)
    (forest : 2*T.edgeFinset.card + 3 ≤ 3*Fintype.card V) :
    Fintype.card V + 3 ≤ 4*(G.edgeFinset \ T.edgeFinset).card := by
  classical
  have sub : T ≤ G := by
    intro x y edge
    exact ((tri x y).mp edge).1
  have row (x : V) : 4 + T.degree x ≤ 2*G.degree x := by
    have h := T.degree_le_of_le (v := x) sub
    have dm := minimum.trans (G.minDegree_le_degree x)
    by_cases three : G.degree x = 3
    · obtain ⟨a,adj,miss⟩ := cubic_uncovered noSquare x three
      have cut : T.neighborFinset x ⊆ (G.neighborFinset x).erase a := by
        intro y hy
        have t := (tri x y).mp ((T.mem_neighborFinset ..).mp hy)
        exact mem_erase.mpr ⟨fun eq => miss (eq ▸ t.2),(G.mem_neighborFinset ..).mpr t.1⟩
      have low := card_le_card cut
      rw [T.card_neighborFinset_eq_degree,card_erase_of_mem ((G.mem_neighborFinset ..).mpr adj),
        G.card_neighborFinset_eq_degree] at low
      omega
    · omega
  have totals := sum_le_sum (s := univ) (fun x _ => row x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    G.sum_degrees_eq_twice_card_edges, T.sum_degrees_eq_twice_card_edges] at totals
  have incl : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr (edgeSet_mono sub (T.mem_edgeFinset.mp he))
  have parts := card_sdiff_add_card_eq_card incl
  omega


theorem uncovered_lower_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hnopow : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    Fintype.card V + 3 ≤
      4 * (G.edgeFinset.filter (fun e => ¬ ∃ z : V, ∀ w ∈ e, G.Adj w z)).card := by
  classical
  let T : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ∃ z : V, G.Adj x z ∧ G.Adj y z
      symm := ⟨fun _ _ ⟨h, z, hx, hy⟩ => ⟨h.symm, z, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
  have hTdef : ∀ x y : V, T.Adj x y ↔ G.Adj x y ∧ ∃ z : V, G.Adj x z ∧ G.Adj y z := fun _ _ => Iff.rfl
  have hno_ge4 : ∀ n : ℕ, 4 ≤ n → ¬ cycleGraph n ⊑ T := by
    intro n hn hsub
    obtain ⟨v, c, hc, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n)).mp hsub
    have h3 := W3ClawFreeQuotient.no_cycle_ge_four_in_T hc4 hTdef hnopow c hc
    omega
  have hfor : 2 * T.edgeFinset.card + 3 ≤ 3 * Fintype.card V :=
    triangle_forest_edge_bound T hno_ge4
  have hsq : ∀ a u b v : V, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v := by
    intro a u b v h1 h2 h3 h4
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (hc4 a b u v hab h1 h2.symm h4.symm h3)
  have hcnt := uncovered_count G T hTdef hmin hsq hfor
  have hfeq : G.edgeFinset \ T.edgeFinset =
      G.edgeFinset.filter (fun e => ¬ ∃ z : V, ∀ w ∈ e, G.Adj w z) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, Finset.mem_filter]
      constructor
      · rintro ⟨hab, hnot⟩
        refine ⟨hab, ?_⟩
        rintro ⟨z, hz⟩
        exact hnot ⟨hab, z, hz a (Sym2.mem_mk_left a b), hz b (Sym2.mem_mk_right a b)⟩
      · rintro ⟨hab, hnot⟩
        refine ⟨hab, ?_⟩
        rintro ⟨_, z, hza, hzb⟩
        refine hnot ⟨z, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hza
        · exact hzb
  rwa [hfeq] at hcnt

end W3TriDensity

namespace W3BlockAux
open SimpleGraph Finset

theorem connected_of_two_conn {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V]
    (hcubic : ∀ x : V, G.degree x = 3)
    (h2c : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) :
    G.Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_contra hnot
  let S : Set V := {x : V | G.Reachable a x}
  have haS : a ∈ S := SimpleGraph.Reachable.refl a
  have hdeg : 0 < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hcubic a]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
  have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
  have hwS : w ∈ S := haw.reachable
  have hwa : w ≠ a := haw.ne'
  obtain ⟨x, hxS, _, y, hyS, hxy⟩ := h2c a S haS ⟨w, hwS, hwa⟩ ⟨b, hnot⟩
  exact hyS (hxS.trans hxy.reachable)

theorem even_card_of_cubic {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ x : V, G.degree x = 3) :
    Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hcubic, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.even_iff]
  omega

end W3BlockAux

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

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∃ v : V, 4 ≤ G.degree v) → 23 ≤ Fintype.card V) ∧
    ((∀ v : V, G.degree v = 3) →
      (∃ a b t : V, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
      30 ≤ Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, G.degree v = 3 ∨ G.degree v = 4) →
    (∃ v : V, G.degree v = 3) →
    (∃ v : V, G.degree v = 4) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    25 ≤ Fintype.card V →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∀ a b : V, G.Adj a b → (∀ t : V, ¬ (G.Adj a t ∧ G.Adj t b)) →
      ∃ (k : ℕ) (w : V) (c : G.Walk w w),
        3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      (∃ B : W, 4 ≤ Q.degree B) ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      (3 * Fintype.card W + 2 ≤ Fintype.card V ∧
        (Even (Fintype.card W) → 3 * Fintype.card W + 4 ≤ Fintype.card V)) ∧
      (∀ B₁ B₂ B₃ : W, Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₁ →
        12 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃) ∧
      (∀ B₁ B₂ B₃ B₄ : W, B₁ ≠ B₃ → B₂ ≠ B₄ →
        Q.Adj B₁ B₂ → Q.Adj B₂ B₃ → Q.Adj B₃ B₄ → Q.Adj B₄ B₁ →
        13 ≤ Q.degree B₁ + Q.degree B₂ + Q.degree B₃ + Q.degree B₄)) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b : V, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∃ v : V, 4 ≤ G.degree v) →
    (∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
    (∃ a b t : V, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b : V, G.Adj a b ∧ ∀ t : V, ¬ (G.Adj a t ∧ G.Adj t b)) →
    23 ≤ Fintype.card V →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    Fintype.card V + 3 ≤
      4 * (G.edgeFinset.filter (fun e => ¬ ∃ z : V, ∀ w ∈ e, G.Adj w z)).card →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b : V, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    Even (Fintype.card V) →
    30 ≤ Fintype.card V →
    (∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
      ∀ x y : V, G.Adj u x → G.Adj u y → ¬ G.Adj x y) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∀ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k → c.IsCycle → c.length = 2 ^ k + 1 →
      Odd (Finset.univ.filter (fun i : Fin c.length =>
        ∀ x y : V, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)).card) →
    (∀ a b c d e f : V,
      G.Adj a b → G.Adj b c → G.Adj c a →
      G.Adj d e → G.Adj e f → G.Adj f d → G.Adj a d → d ≠ b → d ≠ c →
      ∀ b' e' : V, G.Adj b b' → b' ≠ a → b' ≠ c → G.Adj e e' → e' ≠ d → e' ≠ f →
        ¬ G.Adj b' e' ∧ (b' ≠ e' → ∀ z : V, G.Adj b' z → ¬ G.Adj e' z)) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1.H2 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hmin hblock hcov hc4 htri hnontri
  classical
  by_contra hnopow
  have hne : Nonempty V := by
    obtain ⟨a, _, _, _, _, _⟩ := htri
    exact ⟨a⟩
  have hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨2, v, c, by decide, hc, by simpa using hl⟩
  have hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨3, v, c, by decide, hc, by simpa using hl⟩
  have hno16 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨4, v, c, by decide, hc, by simpa using hl⟩
  have hno4816 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 :=
    fun v c hc => ⟨fun h => hno4 ⟨v, c, hc, h⟩, fun h => hno8 ⟨v, c, hc, h⟩, fun h => hno16 ⟨v, c, hc, h⟩⟩
  have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
    by_contra hd
    push Not at hd
    have hd2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2 := by
      intro u v; obtain ⟨p, hp⟩ := hd u v; exact ⟨p, by omega⟩
    exact hnopow (W2DiamTwo.diam_two_c4_or_c8 hmin hd2)
  have hhole5 : ∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val :=
    W2HoleP5.exists_hole_ge_five (G := G) (fun v => hmin.trans (G.minDegree_le_degree v)) hno4
  have hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
    by_contra hnop5
    exact hno4 (W2HoleP5.c4_of_p5_free (G := G) (fun v => hmin.trans (G.minDegree_le_degree v)) hnop5)
  have hord := hH1 V G hmin hno4816
  by_cases hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c
  · have hdeg34 := W3ClawFreeLocal.clawfree_deg_3_or_4 hmin hc4 hcf
    obtain ⟨hd3_ex, hd4_ex⟩ := W3ClawFreeLocal.clawfree_exists_deg3_and_deg4 hmin hcov hc4 hnontri hcf hnopow
    have hdeg3 := W3ClawFreeLocal.clawfree_deg3_unique_tri hmin hc4 hcf
    have hdeg4 := W3ClawFreeLocal.clawfree_deg4_bowtie hc4 hcf
    have hno5 := W3ClawFreeLocal.clawfree_no_c5_walk hmin hc4 hcf hnopow
    have hno45816 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
        c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8 ∧ c.length ≠ 16 :=
      fun v c hc => ⟨(hno4816 v c hc).1, hno5 v c hc, (hno4816 v c hc).2.1, (hno4816 v c hc).2.2⟩
    have hcov3 := W3ClawFreeLocal.clawfree_cov_ge_3 hmin hcov hc4 hcf hnopow
    have h25 := W3ClawFreeLocal.clawfree_bowtie_order_ge_25 hmin hcov hc4 hnontri hcf hnopow
    have hQ := W3ClawFreeQuotient.exists_clawfree_cactus_quotient hc4 hdeg34 hdeg3 hdeg4 hd3_ex hd4_ex hnopow
    have hhole6 : ∃ (m : ℕ) (f : Fin m → V), 6 ≤ m ∧ Function.Injective f ∧
        ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
      obtain ⟨m, f, hm5, hfinj, hfadj⟩ := hhole5
      refine ⟨m, f, ?_, hfinj, hfadj⟩
      by_contra hlt6
      have hm_eq : m = 5 := by omega
      subst hm_eq
      have hcopy : cycleGraph 5 ⊑ G := by
        refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
        intro i j hij
        rw [hfadj]
        rw [cycleGraph_adj'] at hij
        rcases hij with h | h
        · right
          have hi := i.isLt; have hj := j.isLt
          rw [Fin.val_sub] at h
          omega
        · left
          have hi := i.isLt; have hj := j.isLt
          rw [Fin.val_sub] at h
          omega
      exact W3ClawFreeLocal.clawfree_no_c5 hmin hc4 hcf hnopow hcopy
    obtain ⟨k, w, c, hk5, hc, hl⟩ :=
      hH2 V G hmin hblock hdeg34 hd3_ex hd4_ex hcf h25 hno45816 hcov3 hQ hdiam3 hhole6 hp5
    exact hnopow ⟨k, w, c, by omega, hc, hl⟩
  · have hclaw : ∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
      push Not at hcf; exact hcf
    by_cases hnoncub : ∃ v : V, 4 ≤ G.degree v
    · have h23 : 23 ≤ Fintype.card V := hord.1 hnoncub
      have huncov := W3TriDensity.uncovered_lower_bound G hmin hc4 hnopow
      obtain ⟨k, w, c, hk5, hc, hl⟩ :=
        hH3 V G hmin hblock hcov hnoncub hclaw htri hnontri h23 hno4816 huncov hdiam3 hhole5 hp5
      exact hnopow ⟨k, w, c, by omega, hc, hl⟩
    · have hcub : ∀ v : V, G.degree v = 3 := by
        intro v
        have hge3 : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
        have hle3 : G.degree v ≤ 3 := by
          by_contra h4; exact hnoncub ⟨v, by omega⟩
        omega
      have heven : Even (Fintype.card V) := W3BlockAux.even_card_of_cubic hcub
      have h30 : 30 ≤ Fintype.card V := hord.2 hcub htri
      have htrifree : ∃ v0 : V, ∀ x y : V, G.Adj v0 x → G.Adj v0 y → ¬ G.Adj x y := by
        obtain ⟨v, a, b, c, hva, hvb, hvc, hab, hbc, hac, hnab, hnbc, hnac⟩ := hclaw
        refine ⟨v, fun x y hvx hvy => ?_⟩
        have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset ..).mpr ‹_›
        have h3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hNv : ({a, b, c} : Finset V) = G.neighborFinset v :=
          Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hcub v, h3])
        have hx : x ∈ ({a, b, c} : Finset V) := hNv ▸ (G.mem_neighborFinset v x).mpr hvx
        have hy : y ∈ ({a, b, c} : Finset V) := hNv ▸ (G.mem_neighborFinset v y).mpr hvy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hnab
        · exact hnac
        · exact fun h => hnab h.symm
        · exact G.loopless.irrefl _
        · exact hnbc
        · exact fun h => hnac h.symm
        · exact fun h => hnbc h.symm
        · exact G.loopless.irrefl _
      have hconn : G.Connected := W3BlockAux.connected_of_two_conn hcub hblock
      obtain ⟨a, b, t, hab, hat, htb⟩ := htri
      have hiface := R6Triangles.r6_tri_trifree_interface hconn ⟨a, b, t, hab, htb.symm, hat.symm⟩ htrifree
      have hodd : ∀ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k → c.IsCycle → c.length = 2 ^ k + 1 →
          Odd (Finset.univ.filter (fun i : Fin c.length =>
            ∀ x y : V, G.Adj (c.getVert i.val) x → G.Adj (c.getVert i.val) y → ¬ G.Adj x y)).card :=
        fun k w c hk hc hl => R6Triangles.r6_pow2_plus1_odd_trifree hcub hc4 hnopow hk c hc hl
      have hsep : ∀ a b c d e f : V,
          G.Adj a b → G.Adj b c → G.Adj c a →
          G.Adj d e → G.Adj e f → G.Adj f d → G.Adj a d → d ≠ b → d ≠ c →
          ∀ b' e' : V, G.Adj b b' → b' ≠ a → b' ≠ c → G.Adj e e' → e' ≠ d → e' ≠ f →
            ¬ G.Adj b' e' ∧ (b' ≠ e' → ∀ z : V, G.Adj b' z → ¬ G.Adj e' z) :=
        fun a b c d e f h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
          R6Triangles.r6_adj_tri_separated hcub hc4 (fun w cy hcy => (hno4816 w cy hcy).2.1) h1 h2 h3 h4 h5 h6 h7 h8 h9
      obtain ⟨k, w, c, hk5, hc, hl⟩ :=
        hH4 V G hcub hblock hcov heven h30 hiface hno4816 hodd hsep hdiam3 hhole5 hp5
      exact hnopow ⟨k, w, c, by omega, hc, hl⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1

