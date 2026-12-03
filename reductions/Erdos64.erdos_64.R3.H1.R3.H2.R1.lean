import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib

/-!
Deep Structural, Claw-Free Quotient, Diameter-4, and Sharp Order-Bound Reduction of
`Erdos64.erdos_64.R3.H1.R3.H2` (2-connected, `3 <= minDegree`, `diam >= 3`).

Strips `C4, C8, C16` (lifting target to `5 <= k`), eliminates all-triangulated graphs (`W3MainTri`)
and claw-free `minDegree >= 4` (Shauger 1998), proves `minDegree >= 4 => diam >= 4` (`W3DiamFour`),
proves the general cactus-quotient `Q = G / T` cycle-lift `[L + R, L + 2R]` (`W3ClawFreeQuotient`)
yielding `6 <= |W|`, `27 <= |V|` for non-cubic claw-free graphs and `54 <= |W|`, `162 <= |V|`
purely analytically for cubic claw-free graphs (`W3ClawFreeCubic162`), plus Moore bounds (`46, 29, 61`),
uncovered-edge density `|V| + 3 <= 4 |E(U)|`, induced hole `>= 5`, and induced `P5`.

Splits into four subgoals:
- `H1` (closed by accompanying subtree): Unified sharp finite order bounds (`32/38` cubic triangle-free,
  `25` non-cubic triangle-free, `23` non-cubic general, `30` cubic with triangle).
- `H2` (Claw-free core): `deg in {3, 4}`, `exists deg 3`, `162 <= |V|` (cubic) / `27 <= |V|` (non-cubic),
  cactus quotient `Q = G / T` with general cycle-lift `[L + R, L + 2R]`.
- `H3` (Triangle-free core): `25 <= |V|`, cubic `32/38/46`, non-cubic Moore `29/61`, `minDegree >= 4 => diam >= 4`,
  induced hole `>= 5`, induced `P5`.
- `H4` (With-triangle and with-claw core): `23 <= |V|`, cubic `30 <= |V|`, non-triangle edge,
  uncovered-edge density `|V| + 3 <= 4 |E(U)|`, `minDegree >= 4 => diam >= 4`, induced hole `>= 5`, induced `P5`.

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

namespace W3MainTri
open SimpleGraph

section Port

theorem fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

theorem copyOf {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (f : Fin n → V)
    (finj : Function.Injective f)
    (fadj : ∀ a b : Fin n, (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) →
      G.Adj (f b) (f a)) : cycleGraph n ⊑ G :=
  ⟨⟨⟨f, by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · rw [fin_sub_one hn] at h
      exact (fadj a b h).symm
    · rw [fin_sub_one hn] at h
      exact fadj b a h⟩, finj⟩⟩

variable {V : Type*} {G : SimpleGraph V}

theorem Q_copy {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    cycleGraph n ⊑ G := by
  obtain ⟨f, hi, ha, hc⟩ := h
  refine copyOf (by omega) (fun k : Fin n => f k.val) ?_ ?_
  · intro a b hab
    exact Fin.ext (hi _ _ a.isLt b.isLt hab)
  · intro a b hab
    show G.Adj (f b.val) (f a.val)
    have hb := b.isLt
    rcases hab with h1 | ⟨h1, h2⟩
    · rw [← h1]
      exact ha _ (by omega)
    · rw [h1, show b.val = n - 1 by omega]
      exact hc

theorem raw_per {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    ∃ x : ℕ → V, (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b) := by
  obtain ⟨f, hi, ha, hc⟩ := h
  have hn0 : 0 < n := by omega
  refine ⟨fun k => f (k % n), fun k => ?_, fun k => ?_, fun s a b ha2 hb2 hab => ?_⟩
  · show f ((k + n) % n) = f (k % n)
    rw [Nat.add_mod_right]
  · show G.Adj (f (k % n)) (f ((k + 1) % n))
    have h2 := Nat.add_mod k 1 n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at h2
    have h1 := Nat.mod_lt k hn0
    by_cases h : k % n + 1 < n
    · rw [h2, Nat.mod_eq_of_lt h]
      exact ha _ h
    · have e : k % n + 1 = n := by omega
      rw [h2, e, Nat.mod_self, show k % n = n - 1 by omega]
      exact hc
  · have e : (s + a) % n = (s + b) % n := hi _ _ (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) hab
    have e2 : a % n = b % n := Nat.ModEq.add_left_cancel' s e
    rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at e2

theorem per_mul {n : ℕ} {x : ℕ → V} (h : ∀ k, x (k + n) = x k) (m k : ℕ) :
    x (k + m * n) = x k := by
  induction m with
  | zero => simp
  | succ m ih => rw [show k + (m + 1) * n = k + m * n + n by ring, h, ih]

theorem chord {n : ℕ} {x : ℕ → V}
    (hx : (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b)) (s d : ℕ) (hdn : d < n)
    (h : G.Adj (x (s + d)) (x s)) :
    ∃ f : ℕ → V, (∀ a b, a < d + 1 → b < d + 1 → f a = f b → a = b) ∧
      (∀ k, k + 1 < d + 1 → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (d + 1 - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  refine ⟨fun k => x (s + k), fun a b ha2 hb2 hab => hi s a b (by omega) (by omega) hab,
    fun k _ => ha (s + k), h⟩

theorem apex {n : ℕ} {x : ℕ → V}
    (hx : (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b)) (w : V) (s e : ℕ) (hen : e < n)
    (hw : ∀ k, w ≠ x k) (h1 : G.Adj w (x s)) (h2 : G.Adj (x (s + e)) w) :
    ∃ f : ℕ → V, (∀ a b, a < e + 2 → b < e + 2 → f a = f b → a = b) ∧
      (∀ k, k + 1 < e + 2 → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (e + 2 - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  refine ⟨fun k => if k ≤ e then x (s + k) else w, fun a b ha2 hb2 hab => ?_, fun k hk => ?_, ?_⟩
  · have hab2 : (if a ≤ e then x (s + a) else w) = (if b ≤ e then x (s + b) else w) := hab
    by_cases h3 : a ≤ e <;> by_cases h4 : b ≤ e
    · rw [if_pos h3, if_pos h4] at hab2
      exact hi s a b (by omega) (by omega) hab2
    · rw [if_pos h3, if_neg h4] at hab2
      exact absurd hab2.symm (hw _)
    · rw [if_neg h3, if_pos h4] at hab2
      exact absurd hab2 (hw _)
    · omega
  · show G.Adj (if k ≤ e then x (s + k) else w) (if k + 1 ≤ e then x (s + (k + 1)) else w)
    have k0 : k ≤ e := by omega
    rw [if_pos k0]
    by_cases h3 : k + 1 ≤ e
    · rw [if_pos h3]
      exact ha (s + k)
    · rw [if_neg h3, show k = e by omega]
      exact h2
  · show G.Adj (if e + 2 - 1 ≤ e then x (s + (e + 2 - 1)) else w) (if 0 ≤ e then x (s + 0) else w)
    have k0 : ¬ e + 2 - 1 ≤ e := by omega
    rw [if_neg k0, if_pos (Nat.zero_le e)]
    exact h1

theorem detour {g : ℕ} {x y : ℕ → V}
    (hx : (∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b))
    (hy1 : ∀ k, G.Adj (x k) (y k)) (hy2 : ∀ k, G.Adj (y k) (x (k + 1)))
    (hne : ∀ i j, y i ≠ x j) (hyi : ∀ i j, i < g → j < g → y i = y j → i = j)
    (s : ℕ) (hs : s ≤ g) (hg : 1 ≤ g) :
    ∃ f : ℕ → V, (∀ a b, a < g + s → b < g + s → f a = f b → a = b) ∧
      (∀ k, k + 1 < g + s → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g + s - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  have hi0 : ∀ a b, a < g → b < g → x a = x b → a = b := fun a b h1 h2 h =>
    hi 0 a b h1 h2 (by rw [Nat.zero_add, Nat.zero_add]; exact h)
  refine ⟨fun k => if k < 2 * s then (if k % 2 = 0 then x (k / 2) else y (k / 2)) else x (k - s),
    ?_, ?_, ?_⟩
  · intro a b ha2 hb2 hab0
    have hab : (if a < 2 * s then (if a % 2 = 0 then x (a / 2) else y (a / 2)) else x (a - s)) =
      (if b < 2 * s then (if b % 2 = 0 then x (b / 2) else y (b / 2)) else x (b - s)) := hab0
    by_cases a1 : a < 2 * s <;> by_cases b1 : b < 2 * s
    · rw [if_pos a1, if_pos b1] at hab
      by_cases a2 : a % 2 = 0 <;> by_cases b2 : b % 2 = 0
      · rw [if_pos a2, if_pos b2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_pos a2, if_neg b2] at hab
        exact absurd hab.symm (hne _ _)
      · rw [if_neg a2, if_pos b2] at hab
        exact absurd hab (hne _ _)
      · rw [if_neg a2, if_neg b2] at hab
        have := hyi _ _ (by omega) (by omega) hab
        omega
    · rw [if_pos a1, if_neg b1] at hab
      by_cases a2 : a % 2 = 0
      · rw [if_pos a2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_neg a2] at hab
        exact absurd hab (hne _ _)
    · rw [if_neg a1, if_pos b1] at hab
      by_cases b2 : b % 2 = 0
      · rw [if_pos b2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_neg b2] at hab
        exact absurd hab.symm (hne _ _)
    · rw [if_neg a1, if_neg b1] at hab
      have := hi0 _ _ (by omega) (by omega) hab
      omega
  · intro k hk
    show G.Adj (if k < 2 * s then (if k % 2 = 0 then x (k / 2) else y (k / 2)) else x (k - s))
      (if k + 1 < 2 * s then (if (k + 1) % 2 = 0 then x ((k + 1) / 2) else y ((k + 1) / 2))
        else x (k + 1 - s))
    by_cases k1 : k + 1 < 2 * s
    · have k0 : k < 2 * s := by omega
      rw [if_pos k0, if_pos k1]
      by_cases k2 : k % 2 = 0
      · have k3 : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_pos k2, if_neg k3, show (k + 1) / 2 = k / 2 by omega]
        exact hy1 _
      · have k3 : (k + 1) % 2 = 0 := by omega
        rw [if_neg k2, if_pos k3, show (k + 1) / 2 = k / 2 + 1 by omega]
        exact hy2 _
    · rw [if_neg k1]
      by_cases k0 : k < 2 * s
      · have k2 : ¬ k % 2 = 0 := by omega
        rw [if_pos k0, if_neg k2, show k + 1 - s = k / 2 + 1 by omega]
        exact hy2 _
      · rw [if_neg k0, show k + 1 - s = k - s + 1 by omega]
        exact ha _
  · show G.Adj (if g + s - 1 < 2 * s then (if (g + s - 1) % 2 = 0 then x ((g + s - 1) / 2)
        else y ((g + s - 1) / 2)) else x (g + s - 1 - s))
      (if 0 < 2 * s then (if 0 % 2 = 0 then x (0 / 2) else y (0 / 2)) else x (0 - s))
    have e0 : (if 0 < 2 * s then (if 0 % 2 = 0 then x (0 / 2) else y (0 / 2)) else x (0 - s))
        = x 0 := by
      by_cases z : 0 < 2 * s
      · rw [if_pos z, if_pos (Nat.zero_mod 2)]
      · rw [if_neg z, Nat.zero_sub]
    rw [e0]
    by_cases k1 : g + s - 1 < 2 * s
    · have k2 : ¬ (g + s - 1) % 2 = 0 := by omega
      rw [if_pos k1, if_neg k2, show (g + s - 1) / 2 = g - 1 by omega]
      have t := hy2 (g - 1)
      rw [show g - 1 + 1 = 0 + g by omega, hp] at t
      exact t
    · rw [if_neg k1, show g + s - 1 - s = g - 1 by omega]
      have t := ha (g - 1)
      rw [show g - 1 + 1 = 0 + g by omega, hp] at t
      exact t

theorem weave {g : ℕ} {x y : ℕ → V} (T : Finset ℕ)
    (hx : (∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b))
    (hT : ∀ i ∈ T, i < g)
    (hy1 : ∀ k ∈ T, G.Adj (x k) (y k)) (hy2 : ∀ k ∈ T, G.Adj (y k) (x (k + 1)))
    (hne : ∀ i ∈ T, ∀ j, y i ≠ x j) (hyi : ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j) (hg : 1 ≤ g) :
    ∃ f : ℕ → V, (∀ a b, a < g + T.card → b < g + T.card → f a = f b → a = b) ∧
      (∀ k, k + 1 < g + T.card → G.Adj (f k) (f (k + 1))) ∧
      G.Adj (f (g + T.card - 1)) (f 0) := by
  classical
  obtain ⟨hp, ha, hi⟩ := hx
  have hi0 : ∀ a b, a < g → b < g → x a = x b → a = b := fun a b h1 h2 h =>
    hi 0 a b h1 h2 (by rw [Nat.zero_add, Nat.zero_add]; exact h)
  obtain ⟨c, hc0, hcs, hcm, hcg⟩ : ∃ c : ℕ → ℕ, c 0 = 0 ∧
      (∀ k, c (k + 1) = c k + if k ∈ T then 1 else 0) ∧ (∀ a b, a ≤ b → c a ≤ c b) ∧
      c g = T.card := by
    refine ⟨Nat.count (fun i => i ∈ T), Nat.count_zero _, fun k => Nat.count_succ _ _,
      fun a b h => Nat.count_monotone _ h, ?_⟩
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hT i h, h⟩⟩
  obtain ⟨q, q0, qs⟩ : ∃ q : ℕ → ℕ, q 0 = 0 ∧
      ∀ n, q (n + 1) = if q n % 2 = 0 ∧ q n / 2 ∉ T then q n + 2 else q n + 1 :=
    ⟨fun n => Nat.rec 0 (fun _ r => if r % 2 = 0 ∧ r / 2 ∉ T then r + 2 else r + 1) n,
      rfl, fun n => rfl⟩
  have inv : ∀ n, (q n % 2 = 1 → q n / 2 ∈ T) ∧ n = q n / 2 + c (q n / 2) + q n % 2 := by
    intro n
    induction n with
    | zero =>
      rw [q0]
      exact ⟨fun h => by omega, by simp [hc0]⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      by_cases hA : q n % 2 = 0 ∧ q n / 2 ∉ T
      · have h0 := hA.1
        rw [qs n, if_pos hA, show (q n + 2) / 2 = q n / 2 + 1 by omega, hcs, if_neg hA.2]
        exact ⟨fun h => by omega, by omega⟩
      · rw [qs n, if_neg hA]
        by_cases hpar : q n % 2 = 0
        · have hT2 : q n / 2 ∈ T := by
            by_contra h
            exact hA ⟨hpar, h⟩
          rw [show (q n + 1) / 2 = q n / 2 by omega]
          exact ⟨fun _ => hT2, by omega⟩
        · have hT2 := i1 (by omega)
          rw [show (q n + 1) / 2 = q n / 2 + 1 by omega, hcs, if_pos hT2]
          exact ⟨fun h => by omega, by omega⟩
  have hlt : ∀ n, n < g + T.card → q n / 2 < g := by
    intro n hn
    by_contra h
    have h1 := hcm g (q n / 2) (by omega)
    have h2 := (inv n).2
    omega
  have hTc : ∀ k, k ∈ T → c k + 1 ≤ T.card := by
    intro k hk
    have h1 := hcm (k + 1) g (hT k hk)
    rw [hcs, if_pos hk] at h1
    omega
  have hadj : ∀ k, G.Adj (if q k % 2 = 0 then x (q k / 2) else y (q k / 2))
      (if q (k + 1) % 2 = 0 then x (q (k + 1) / 2) else y (q (k + 1) / 2)) := by
    intro k
    obtain ⟨i1, _⟩ := inv k
    by_cases hA : q k % 2 = 0 ∧ q k / 2 ∉ T
    · have h0 := hA.1
      have e : q (k + 1) = q k + 2 := by rw [qs k, if_pos hA]
      rw [e, if_pos h0, if_pos (show (q k + 2) % 2 = 0 by omega),
        show (q k + 2) / 2 = q k / 2 + 1 by omega]
      exact ha _
    · have e : q (k + 1) = q k + 1 := by rw [qs k, if_neg hA]
      rw [e]
      by_cases hpar : q k % 2 = 0
      · have hT2 : q k / 2 ∈ T := by
          by_contra h
          exact hA ⟨hpar, h⟩
        rw [if_pos hpar, if_neg (show ¬ (q k + 1) % 2 = 0 by omega),
          show (q k + 1) / 2 = q k / 2 by omega]
        exact hy1 _ hT2
      · rw [if_neg hpar, if_pos (show (q k + 1) % 2 = 0 by omega),
          show (q k + 1) / 2 = q k / 2 + 1 by omega]
        exact hy2 _ (i1 (by omega))
  have hend : q (g + T.card) = 2 * g := by
    obtain ⟨e1, e2⟩ := inv (g + T.card)
    have h1 : ¬ q (g + T.card) / 2 < g := by
      intro h
      have h3 := hcm (q (g + T.card) / 2) g (by omega)
      by_cases hpar : q (g + T.card) % 2 = 1
      · have := hTc _ (e1 hpar)
        omega
      · omega
    have h2 : ¬ g < q (g + T.card) / 2 := by
      intro h
      have h3 := hcm g (q (g + T.card) / 2) (by omega)
      omega
    have h4 : q (g + T.card) / 2 = g := by omega
    rw [h4, hcg] at e2
    omega
  refine ⟨fun n => if q n % 2 = 0 then x (q n / 2) else y (q n / 2), ?_, fun k _ => hadj k, ?_⟩
  · intro a b ha2 hb2 hab0
    have hab : (if q a % 2 = 0 then x (q a / 2) else y (q a / 2)) =
      (if q b % 2 = 0 then x (q b / 2) else y (q b / 2)) := hab0
    obtain ⟨a1, a3⟩ := inv a
    obtain ⟨b1, b3⟩ := inv b
    have la := hlt a ha2
    have lb := hlt b hb2
    by_cases a2 : q a % 2 = 0 <;> by_cases b2 : q b % 2 = 0
    · rw [if_pos a2, if_pos b2] at hab
      have e := hi0 _ _ la lb hab
      rw [e] at a3
      omega
    · rw [if_pos a2, if_neg b2] at hab
      exact absurd hab.symm (hne _ (b1 (by omega)) _)
    · rw [if_neg a2, if_pos b2] at hab
      exact absurd hab (hne _ (a1 (by omega)) _)
    · rw [if_neg a2, if_neg b2] at hab
      have e := hyi _ (a1 (by omega)) _ (b1 (by omega)) hab
      rw [e] at a3
      omega
  · show G.Adj (if q (g + T.card - 1) % 2 = 0 then x (q (g + T.card - 1) / 2)
        else y (q (g + T.card - 1) / 2)) (if q 0 % 2 = 0 then x (q 0 / 2) else y (q 0 / 2))
    have t := hadj (g + T.card - 1)
    rw [show g + T.card - 1 + 1 = g + T.card by omega, hend,
      if_pos (show 2 * g % 2 = 0 by omega), show 2 * g / 2 = g by omega] at t
    have xg := hp 0
    rw [Nat.zero_add] at xg
    rw [q0, if_pos (Nat.zero_mod 2), Nat.zero_div, ← xg]
    exact t

theorem pow_window (g : ℕ) (hg : 5 ≤ g) : ∃ k, 2 ≤ k ∧ g ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * g := by
  have h3 : g < 2 ^ (Nat.log 2 g + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
  refine ⟨Nat.log 2 g + 1, ?_, h3.le, ?_⟩
  · by_contra h
    have h1 : Nat.log 2 g + 1 ≤ 1 := by omega
    have h2 : 2 ^ (Nat.log 2 g + 1) ≤ 2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) h1) (by norm_num)
    omega
  · rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show g ≠ 0 by omega)
    omega

theorem exists_cycle [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v, 3 ≤ G.degree v) : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V,
      (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0) := by
  classical
  have hb : ∀ m (f : ℕ → V), ((∀ a b, a ≤ m → b ≤ m → f a = f b → a = b) ∧
      ∀ k, k < m → G.Adj (f k) (f (k + 1))) → m < Fintype.card V := by
    intro m f hf
    have := Fintype.card_le_of_injective (fun k : Fin (m + 1) => f k.val)
      (fun a b hab => Fin.ext (hf.1 _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) hab))
    rw [Fintype.card_fin] at this
    omega
  have hex : ∃ t, ∃ m, ∃ f : ℕ → V, ((∀ a b, a ≤ m → b ≤ m → f a = f b → a = b) ∧
      ∀ k, k < m → G.Adj (f k) (f (k + 1))) ∧ m + t = Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Fintype.card V, 0, fun _ => v,
      ⟨fun a b ha hb _ => by omega, fun k hk => by omega⟩, by omega⟩
  obtain ⟨m, f, hf, hm⟩ := Nat.find_spec hex
  have hmax : ∀ m2 (f2 : ℕ → V), ((∀ a b, a ≤ m2 → b ≤ m2 → f2 a = f2 b → a = b) ∧
      ∀ k, k < m2 → G.Adj (f2 k) (f2 (k + 1))) → m2 ≤ m := by
    intro m2 f2 hf2
    have h1 := hb m2 f2 hf2
    have h2 := Nat.find_min' hex
      ⟨m2, f2, hf2, show m2 + (Fintype.card V - m2) = Fintype.card V by omega⟩
    omega
  have hnb : ∀ w, G.Adj (f 0) w → ∃ j, j ≤ m ∧ f j = w := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have hP : (∀ a b, a ≤ m + 1 → b ≤ m + 1 →
        (fun k => if k = 0 then w else f (k - 1)) a =
          (fun k => if k = 0 then w else f (k - 1)) b → a = b) ∧
        ∀ k, k < m + 1 → G.Adj ((fun k => if k = 0 then w else f (k - 1)) k)
          ((fun k => if k = 0 then w else f (k - 1)) (k + 1)) := by
      refine ⟨fun a b ha hb hab0 => ?_, fun k hk => ?_⟩
      · have hab : (if a = 0 then w else f (a - 1)) = (if b = 0 then w else f (b - 1)) := hab0
        by_cases a0 : a = 0 <;> by_cases b0 : b = 0
        · omega
        · rw [if_pos a0, if_neg b0] at hab
          exact absurd hab.symm (hcon _ (by omega))
        · rw [if_neg a0, if_pos b0] at hab
          exact absurd hab (hcon _ (by omega))
        · rw [if_neg a0, if_neg b0] at hab
          have := hf.1 _ _ (by omega) (by omega) hab
          omega
      · show G.Adj (if k = 0 then w else f (k - 1)) (if k + 1 = 0 then w else f (k + 1 - 1))
        have k1 : ¬ k + 1 = 0 := by omega
        rw [if_neg k1]
        by_cases k0 : k = 0
        · rw [if_pos k0, k0]
          exact hw.symm
        · rw [if_neg k0]
          have t := hf.2 (k - 1) (by omega)
          rw [show k - 1 + 1 = k + 1 - 1 by omega] at t
          exact t
    have := hmax _ _ hP
    omega
  have hj : ∃ j, 3 ≤ j ∧ j ≤ m ∧ G.Adj (f 0) (f j) := by
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborFinset (f 0) ⊆ insert (f 1) (singleton (f 2)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, hjm, rfl⟩ := hnb w hw
      have h3 : j < 3 := by
        by_contra h
        exact hcon j (by omega) hjm hw
      have h0 : j ≠ 0 := by
        rintro rfl
        exact (G.ne_of_adj hw) rfl
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1 := Finset.card_le_card hsub
    have h2 : (insert (f 1) (singleton (f 2)) : Finset V).card ≤ 2 := Finset.card_le_two
    have h3 := hdeg (f 0)
    rw [← card_neighborFinset_eq_degree] at h3
    omega
  obtain ⟨j, hj3, hjm, hadj⟩ := hj
  exact ⟨j + 1, by omega, f, fun a b ha hb hab => hf.1 a b (by omega) (by omega) hab,
    fun k hk => hf.2 k (by omega), hadj.symm⟩

theorem main_tri_core
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htri : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (hex : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  obtain ⟨g, ⟨hg4, hQ⟩, hmin⟩ : ∃ g, (4 ≤ g ∧ ∃ f : ℕ → V,
      (∀ a b, a < g → b < g → f a = f b → a = b) ∧
      (∀ k, k + 1 < g → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g - 1)) (f 0)) ∧
      ∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hg5 : 5 ≤ g := by
    by_contra h
    have e : g = 4 := by omega
    subst e
    obtain ⟨f, hi, ha, hc⟩ := hQ
    rcases hc4 (f 0) (f 1) (f 2) (f 3) (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega)) hc
      with h | h
    · have := hi 0 2 (by omega) (by omega) h
      omega
    · have := hi 1 3 (by omega) (by omega) h
      omega
  obtain ⟨x, hx⟩ := raw_per (by omega) hQ
  have hp := hx.1
  have ha := hx.2.1
  have hi := hx.2.2
  have nochord : ∀ s d, 2 ≤ d → d + 2 ≤ g → ¬ G.Adj (x (s + d)) (x s) := by
    intro s d h2 hd h
    have q1 := chord hx s d (by omega) h
    have q2 := chord hx (s + d) (g - d) (by omega) (by
      rw [show s + d + (g - d) = s + g by omega, hp]
      exact h.symm)
    by_cases h3 : 4 ≤ d + 1
    · have := hmin _ h3 q1
      omega
    · have := hmin (g - d + 1) (by omega) q2
      omega
  choose y hy1 hy2 using fun k => htri (x k) (x (k + 1)) (ha k)
  have hya : ∀ i t, y i ≠ x (i + t) := by
    intro i t h
    have e : x (i + t) = x (i + t % g) :=
      calc x (i + t) = x (i + t % g + t / g * g) := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
        _ = x (i + t % g) := per_mul hp _ _
    rw [e] at h
    have hr := Nat.mod_lt t (show 0 < g by omega)
    generalize t % g = r at h hr
    have a1 := hy1 i
    have a2 := hy2 i
    rw [h] at a1 a2
    by_cases r0 : r = 0
    · subst r0
      exact (G.ne_of_adj a1) rfl
    by_cases r1 : r = 1
    · subst r1
      exact (G.ne_of_adj a2) rfl
    by_cases r2 : r + 2 ≤ g
    · exact nochord i r (by omega) r2 a1.symm
    · refine nochord (i + 1) (g - 2) (by omega) (by omega) ?_
      rw [show i + 1 + (g - 2) = i + r by omega]
      exact a2
  have hne : ∀ i j, y i ≠ x j := by
    intro i j
    by_cases h : i ≤ j
    · have := hya i (j - i)
      rwa [show i + (j - i) = j by omega] at this
    · have hig : i ≤ i * g := Nat.le_mul_of_pos_right i (by omega)
      have := hya i (j + i * g - i)
      rw [show i + (j + i * g - i) = j + i * g by omega, per_mul hp] at this
      exact this
  have apexfar : ∀ w s e, (∀ k, w ≠ x k) → 2 ≤ e → e + 2 ≤ g → G.Adj w (x s) →
      G.Adj (x (s + e)) w → False := by
    intro w s e hw h2 he a1 a2
    have c4 : ∀ t, G.Adj w (x t) → G.Adj (x (t + 2)) w → False := by
      intro t b1 b2
      rcases hc4 (x t) (x (t + 1)) (x (t + 2)) w (ha t) (ha (t + 1)) b2 b1 with h | h
      · have := hi t 0 2 (by omega) (by omega) h
        omega
      · exact hw _ h.symm
    by_cases e2 : e = 2
    · subst e2
      exact c4 s a1 a2
    by_cases e3 : e + 3 ≤ g
    · have q := apex hx w s e (by omega) hw a1 a2
      have := hmin _ (by omega) q
      omega
    · refine c4 (s + e) a2.symm ?_
      rw [show s + e + 2 = s + g by omega, hp]
      exact a1.symm
  have key : ∀ i j, i < j → j < g → y i ≠ y j := by
    intro i j hij hj h
    have b1 := hy1 j
    have b2 := hy2 j
    rw [← h] at b1 b2
    by_cases d1 : j = i + 1
    · subst d1
      exact apexfar (y i) i 2 (hne i) (by omega) (by omega) (hy1 i).symm b2.symm
    by_cases d2 : j + 2 ≤ i + g
    · refine apexfar (y i) i (j - i) (hne i) (by omega) (by omega) (hy1 i).symm ?_
      rw [show i + (j - i) = j by omega]
      exact b1
    · refine apexfar (y i) j 2 (hne i) (by omega) (by omega) b1.symm ?_
      rw [show j + 2 = i + 1 + g by omega, hp]
      exact (hy2 i).symm
  have hyi : ∀ i j, i < g → j < g → y i = y j → i = j := by
    intro i j hi2 hj2 h
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with h1 | h1
    · exact key i j h1 hj2 h
    · exact key j i h1 hi2 h.symm
  obtain ⟨k, hk2, hk1, hk3⟩ := pow_window g hg5
  have q := detour hx hy1 hy2 hne hyi (2 ^ k - g) (by omega) (by omega)
  rw [show g + (2 ^ k - g) = 2 ^ k by omega] at q
  exact ⟨k, hk2, Q_copy (by omega) q⟩

theorem shortest_window_core
    (hex : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ∃ g, 5 ≤ g ∧ ∃ x : ℕ → V, ((∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b)) ∧
      (∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n) ∧
      ∀ T : Finset ℕ, (∀ i ∈ T, i < g) →
        (∀ i ∈ T, ∃ w, G.Adj (x i) w ∧ G.Adj w (x (i + 1))) →
        ∃ f : ℕ → V, (∀ a b, a < g + T.card → b < g + T.card → f a = f b → a = b) ∧
          (∀ k, k + 1 < g + T.card → G.Adj (f k) (f (k + 1))) ∧
          G.Adj (f (g + T.card - 1)) (f 0) := by
  classical
  have hex2 := hex
  obtain ⟨g, ⟨hg4, hQ⟩, hmin⟩ : ∃ g, (4 ≤ g ∧ ∃ f : ℕ → V,
      (∀ a b, a < g → b < g → f a = f b → a = b) ∧
      (∀ k, k + 1 < g → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g - 1)) (f 0)) ∧
      ∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hg5 : 5 ≤ g := by
    by_contra h
    have e : g = 4 := by omega
    subst e
    obtain ⟨f, hi, ha, hc⟩ := hQ
    rcases hc4 (f 0) (f 1) (f 2) (f 3) (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega)) hc
      with h | h
    · have := hi 0 2 (by omega) (by omega) h
      omega
    · have := hi 1 3 (by omega) (by omega) h
      omega
  obtain ⟨x, hx⟩ := raw_per (by omega) hQ
  have hp := hx.1
  have ha := hx.2.1
  have hi := hx.2.2
  have nochord : ∀ s d, 2 ≤ d → d + 2 ≤ g → ¬ G.Adj (x (s + d)) (x s) := by
    intro s d h2 hd h
    have q1 := chord hx s d (by omega) h
    have q2 := chord hx (s + d) (g - d) (by omega) (by
      rw [show s + d + (g - d) = s + g by omega, hp]
      exact h.symm)
    by_cases h3 : 4 ≤ d + 1
    · have := hmin _ h3 q1
      omega
    · have := hmin (g - d + 1) (by omega) q2
      omega
  refine ⟨g, hg5, x, hx, hmin, ?_⟩
  intro T hT htri
  have hsel : ∀ k, ∃ w, k ∈ T → G.Adj (x k) w ∧ G.Adj w (x (k + 1)) := by
    intro k
    by_cases h : k ∈ T
    · obtain ⟨w, hw⟩ := htri k h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨x 0, fun h2 => absurd h2 h⟩
  choose y hy using hsel
  have hy1 : ∀ k ∈ T, G.Adj (x k) (y k) := fun k hk => (hy k hk).1
  have hy2 : ∀ k ∈ T, G.Adj (y k) (x (k + 1)) := fun k hk => (hy k hk).2
  have hya : ∀ i ∈ T, ∀ t, y i ≠ x (i + t) := by
    intro i hiT t h
    have e : x (i + t) = x (i + t % g) :=
      calc x (i + t) = x (i + t % g + t / g * g) := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
        _ = x (i + t % g) := per_mul hp _ _
    rw [e] at h
    have hr := Nat.mod_lt t (show 0 < g by omega)
    generalize t % g = r at h hr
    have a1 := hy1 i hiT
    have a2 := hy2 i hiT
    rw [h] at a1 a2
    by_cases r0 : r = 0
    · subst r0
      exact (G.ne_of_adj a1) rfl
    by_cases r1 : r = 1
    · subst r1
      exact (G.ne_of_adj a2) rfl
    by_cases r2 : r + 2 ≤ g
    · exact nochord i r (by omega) r2 a1.symm
    · refine nochord (i + 1) (g - 2) (by omega) (by omega) ?_
      rw [show i + 1 + (g - 2) = i + r by omega]
      exact a2
  have hne : ∀ i ∈ T, ∀ j, y i ≠ x j := by
    intro i hiT j
    by_cases h : i ≤ j
    · have := hya i hiT (j - i)
      rwa [show i + (j - i) = j by omega] at this
    · have hig : i ≤ i * g := Nat.le_mul_of_pos_right i (by omega)
      have := hya i hiT (j + i * g - i)
      rw [show i + (j + i * g - i) = j + i * g by omega, per_mul hp] at this
      exact this
  have apexfar : ∀ w s e, (∀ k, w ≠ x k) → 2 ≤ e → e + 2 ≤ g → G.Adj w (x s) →
      G.Adj (x (s + e)) w → False := by
    intro w s e hw h2 he a1 a2
    have c4 : ∀ t, G.Adj w (x t) → G.Adj (x (t + 2)) w → False := by
      intro t b1 b2
      rcases hc4 (x t) (x (t + 1)) (x (t + 2)) w (ha t) (ha (t + 1)) b2 b1 with h | h
      · have := hi t 0 2 (by omega) (by omega) h
        omega
      · exact hw _ h.symm
    by_cases e2 : e = 2
    · subst e2
      exact c4 s a1 a2
    by_cases e3 : e + 3 ≤ g
    · have q := apex hx w s e (by omega) hw a1 a2
      have := hmin _ (by omega) q
      omega
    · refine c4 (s + e) a2.symm ?_
      rw [show s + e + 2 = s + g by omega, hp]
      exact a1.symm
  have key : ∀ i ∈ T, ∀ j ∈ T, i < j → j < g → y i ≠ y j := by
    intro i hiT j hjT hij hj h
    have b1 := hy1 j hjT
    have b2 := hy2 j hjT
    rw [← h] at b1 b2
    by_cases d1 : j = i + 1
    · subst d1
      exact apexfar (y i) i 2 (hne i hiT) (by omega) (by omega) (hy1 i hiT).symm b2.symm
    by_cases d2 : j + 2 ≤ i + g
    · refine apexfar (y i) i (j - i) (hne i hiT) (by omega) (by omega) (hy1 i hiT).symm ?_
      rw [show i + (j - i) = j by omega]
      exact b1
    · refine apexfar (y i) j 2 (hne i hiT) (by omega) (by omega) b1.symm ?_
      rw [show j + 2 = i + 1 + g by omega, hp]
      exact (hy2 i hiT).symm
  have hyi : ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j := by
    intro i hiT j hjT h
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with h1 | h1
    · exact key i hiT j hjT h1 (hT j hjT) h
    · exact key j hjT i hiT h1 (hT i hiT) h.symm
  exact weave T hx hT hy1 hy2 hne hyi (by omega)

theorem few_triangles [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno : ∀ k, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G) :
    ∃ g, 5 ≤ g ∧ ∃ x : ℕ → V, ((∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b)) ∧
      (∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n) ∧
      ∀ T : Finset ℕ, (∀ i ∈ T, i < g) →
        (∀ i ∈ T, ∃ w, G.Adj (x i) w ∧ G.Adj w (x (i + 1))) →
        ∀ k, g ≤ 2 ^ k → g + T.card < 2 ^ k := by
  obtain ⟨g, hg5, x, hx, hmin, hw⟩ := shortest_window_core (exists_cycle hdeg) hc4
  refine ⟨g, hg5, x, hx, hmin, ?_⟩
  intro T hT htri k hk
  by_contra hcon
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 2 ^ k - g ≤ T.card by omega)
  have q := hw S (fun i hi => hT i (hS hi)) (fun i hi => htri i (hS hi))
  rw [hcard, show g + (2 ^ k - g) = 2 ^ k by omega] at q
  have hk2 : 2 ≤ k := by
    by_contra h
    have h2 : 2 ^ k ≤ 2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (show k ≤ 1 by omega)) (by norm_num)
    omega
  exact hno k hk2 (Q_copy (by omega) q)

theorem copy_Q {n : ℕ} (hn : 3 ≤ n) (h : cycleGraph n ⊑ G) :
    ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0) := by
  obtain ⟨c⟩ := h
  have hn0 : 0 < n := by omega
  refine ⟨fun k => c ⟨k % n, Nat.mod_lt k hn0⟩, fun a b ha hb hab => ?_, fun k hk => ?_, ?_⟩
  · have e : a % n = b % n := congrArg Fin.val (c.injective hab)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  · refine c.toHom.map_adj ?_
    rw [cycleGraph_adj']
    right
    rw [fin_sub_one (by omega)]
    left
    show k % n + 1 = (k + 1) % n
    rw [Nat.mod_eq_of_lt (show k < n by omega), Nat.mod_eq_of_lt hk]
  · refine c.toHom.map_adj ?_
    rw [cycleGraph_adj']
    right
    rw [fin_sub_one (by omega)]
    right
    show 0 % n = 0 ∧ (n - 1) % n + 1 = n
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    exact ⟨rfl, by omega⟩

theorem main_tri [Fintype V] [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v, 3 ≤ G.degree v)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htri : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G :=
  main_tri_core hc4 htri (exists_cycle hdeg)

end Port

end W3MainTri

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

/- Moore lower bounds for non-cubic high-girth graphs and triangle-free non-cubic
root-pattern dichotomy (five patterns or at least 29 vertices). -/

namespace W3TriFreeMoore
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

end W3TriFreeMoore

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


end LocalStructure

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
        6 ≤ Fintype.card W ∧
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
  -- Non-cubic clause: ∃ B, 4 ≤ deg B; 6 ≤ |W|; 27 ≤ |V|!
  have hnoncub_clause : (∃ v : V, G.degree v = 4) →
      (∃ B : W, 4 ≤ Q.degree B) ∧
      6 ≤ Fintype.card W ∧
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
    exact ⟨hex4, hW6, hV27, hcard_ge, hcard_even⟩
  exact ⟨W, inferInstance, Q, inferInstance, hneW, hmin, horder_edge, hcycle_lift,
    hcubic_clause, hnoncub_clause, htri_Q, hc4_Q, hc6_Q, hc7_Q, hc8_Q⟩

end W3ClawFreeQuotient

/- Purely analytic order lower bounds for finite cubic graphs avoiding
    cycles of lengths 3, 4, 6, 7, 8, 11, 12 (and 13):
    - With a C_5: at least 60 vertices.
    - With a C_9 (and no C_5): at least 54 vertices.
    - With a C_10 (and no C_5, C_9): at least 60 vertices.
    - With girth at least 11: at least 94 vertices (Moore depth-5 tree).
    Combining these gives at least 54 vertices unconditionally. -/

namespace W3ClawFreeCubic162

open SimpleGraph Finset

/- Section 1: Cycle, ring, arc, and cubic-neighbor helpers -/

private lemma isCycle_three_le_length {W : Type*} {Q : SimpleGraph W}
    {v : W} {c : Q.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons h1 p1 =>
    cases p1 with
    | nil => exact (Q.irrefl h1).elim
    | cons h2 p2 =>
      cases p2 with
      | nil =>
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hnd
        exact (hnd.1 Sym2.eq_swap).elim
      | cons h3 p3 =>
        simp only [Walk.length_cons]
        omega

private lemma exists_walk_of_chain {W : Type*} {Q : SimpleGraph W} :
    ∀ (l : List W) (a b : W) (hne : l ≠ []), l.IsChain Q.Adj →
      l.head hne = a → l.getLast hne = b →
      ∃ p : Q.Walk a b, p.support = l ∧ p.length + 1 = l.length
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [x], a, b, _, _, ha, hb => by
    simp only [List.head_cons, List.getLast_singleton] at ha hb
    subst ha; subst hb
    exact ⟨Walk.nil, rfl, rfl⟩
  | x :: y :: rest, a, b, _, hch, ha, hb => by
    simp only [List.head_cons] at ha
    subst ha
    have hab : Q.Adj x y := (List.isChain_cons_cons.mp hch).1
    have htail : (y :: rest).IsChain Q.Adj := (List.isChain_cons_cons.mp hch).2
    have hb' : (y :: rest).getLast (by simp) = b := by
      simpa [List.getLast_cons] using hb
    obtain ⟨p, hsup, hlen⟩ := exists_walk_of_chain (y :: rest) y b (by simp) htail rfl hb'
    refine ⟨Walk.cons hab p, ?_, ?_⟩
    · rw [Walk.support_cons, hsup]
    · rw [Walk.length_cons]
      simp only [List.length_cons] at hlen ⊢
      omega

private lemma not_mem_edges_of_isPath_two_le {W : Type*} {Q : SimpleGraph W}
    {u v : W} (p : Q.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | cons h1 p' =>
    rename_i x
    have hsup : (Walk.cons h1 p').support = v :: p'.support := rfl
    have hnd : (v :: p'.support).Nodup := hsup ▸ hp.support_nodup
    have hv_not : v ∉ p'.support := (List.nodup_cons.mp hnd).1
    have hp'_nd : p'.support.Nodup := (List.nodup_cons.mp hnd).2
    have hlen' : 1 ≤ p'.length := by simp at hlen; omega
    have hxu : x ≠ u := by
      intro hEq
      subst hEq
      cases p' with
      | nil => simp at hlen'
      | cons h2 q =>
        have hu_mem : x ∈ q.support := Walk.end_mem_support q
        exact (List.nodup_cons.mp hp'_nd).1 hu_mem
    have hvu : v ≠ u := fun hEq => hv_not (hEq ▸ Walk.end_mem_support p')
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨huv, _⟩ | ⟨hux, _⟩
      · exact hvu huv.symm
      · exact hxu hux.symm
    · intro hmem
      exact hv_not (Walk.mem_support_of_mem_edges hmem (by simp))

private lemma exists_cycle_of_ring {W : Type*} {Q : SimpleGraph W}
    (l : List W) (hlen : 3 ≤ l.length) (hnd : l.Nodup)
    (hch : l.IsChain Q.Adj) (hcl : ∀ h : l ≠ [], Q.Adj (l.getLast h) (l.head h)) :
    ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = l.length := by
  have hne : l ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨p, hsup, hplen⟩ := exists_walk_of_chain l (l.head hne) (l.getLast hne) hne hch rfl rfl
  have hp_path : p.IsPath := Walk.IsPath.mk' (by rw [hsup]; exact hnd)
  have hnotmem : s(l.getLast hne, l.head hne) ∉ p.edges :=
    not_mem_edges_of_isPath_two_le p hp_path (by omega)
  refine ⟨l.getLast hne, Walk.cons (hcl hne) p, ?_, ?_⟩
  · exact (Walk.cons_isCycle_iff p (hcl hne)).mpr ⟨hp_path, hnotmem⟩
  · simp [Walk.length_cons, hplen]

private lemma fin_val_one_of_gt {k : ℕ} [NeZero k] (hk : 1 < k) : (1 : Fin k).val = 1 := by
  rw [Fin.val_one' k]
  exact Nat.mod_eq_of_lt hk

private lemma exists_ring_of_cycle {W : Type*} {Q : SimpleGraph W}
    {v0 : W} {c : Q.Walk v0 v0} (hc : c.IsCycle) {k : ℕ} [NeZero k]
    (hk : c.length = k) (hk3 : 3 ≤ k) :
    ∃ v : Fin k → W, Function.Injective v ∧ ∀ i : Fin k, Q.Adj (v i) (v (i + 1)) := by
  refine ⟨fun i => c.getVert i.val, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have hsup_len : c.support.length = k + 1 := by rw [Walk.length_support, hk]
    have htail_nd : c.support.tail.Nodup := hc.support_nodup
    have hdrop_eq : ∀ r : Fin k,
        c.getVert r.val = c.support.tail[if r.val = 0 then k - 1 else r.val - 1]'(by
          simp [List.length_tail, hsup_len]; split_ifs <;> omega) := by
      intro r
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte]
        have h1 : c.getVert 0 = c.getVert c.length := by
          rw [Walk.getVert_zero, Walk.getVert_length]
        rw [h1, Walk.getVert_eq_support_getElem c le_rfl]
        rw [List.getElem_tail]
        congr 1
        omega
      · simp only [hr, ↓reduceIte]
        rw [Walk.getVert_eq_support_getElem c (by omega)]
        rw [List.getElem_tail]
        congr 1
        omega
    rw [hdrop_eq i, hdrop_eq j] at hij
    let fi : Fin c.support.tail.length :=
      ⟨if i.val = 0 then k - 1 else i.val - 1, by simp [List.length_tail, hsup_len]; split_ifs <;> omega⟩
    let fj : Fin c.support.tail.length :=
      ⟨if j.val = 0 then k - 1 else j.val - 1, by simp [List.length_tail, hsup_len]; split_ifs <;> omega⟩
    have hidx : fi = fj := (List.nodup_iff_injective_getElem.mp htail_nd) hij
    ext
    have hidx' : (if i.val = 0 then k - 1 else i.val - 1) =
        (if j.val = 0 then k - 1 else j.val - 1) := congrArg Fin.val hidx
    split_ifs at hidx' with hi hj hj <;> omega
  · intro i
    have hsucc := c.adj_getVert_succ (by omega : i.val < c.length)
    have h1k : (1 : Fin k).val = 1 := fin_val_one_of_gt (by omega)
    by_cases hi : i.val + 1 < k
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1k]
        exact Nat.mod_eq_of_lt hi
      simpa [hval] using hsucc
    · have hi_eq : i.val + 1 = k := by omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, h1k, hi_eq, Nat.mod_self]
      have hgv : c.getVert (i.val + 1) = c.getVert 0 := by
        rw [hi_eq, ← hk, Walk.getVert_length, Walk.getVert_zero]
      simpa [hval, hgv] using hsucc

private lemma fin_sub_add_sub {k : ℕ} [NeZero k] {i j : Fin k} (hij : i ≠ j) :
    (j - i).val + (i - j).val = k := by
  have hne1 : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hne2 : i - j ≠ 0 := sub_ne_zero.mpr hij
  have hpos1 : 0 < (j - i).val := Nat.pos_of_ne_zero (fun h => hne1 (Fin.ext h))
  have hpos2 : 0 < (i - j).val := Nat.pos_of_ne_zero (fun h => hne2 (Fin.ext h))
  have hlt1 : (j - i).val < k := (j - i).isLt
  have hlt2 : (i - j).val < k := (i - j).isLt
  have hsum : ((j - i).val + (i - j).val) % k = 0 := by
    have h0 : ((j - i) + (i - j)).val = (0 : Fin k).val := congrArg Fin.val (by simp)
    rw [Fin.val_add, Fin.val_zero] at h0
    exact h0
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hm1 : m = 1 := by nlinarith
  rw [hm, hm1, mul_one]

private lemma exists_arc_fwd {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) :
    ∃ arc : List W,
      arc.length = (j - i).val + 1 ∧
      arc.Nodup ∧
      arc.IsChain Q.Adj ∧
      (∀ x ∈ arc, ∃ r : Fin k, x = v r) ∧
      (∀ h : arc ≠ [], arc.head h = v i) ∧
      (∀ h : arc ≠ [], arc.getLast h = v j) := by
  let d := (j - i).val
  let arc := (List.range (d + 1)).map (fun t : ℕ => v (i + ⟨t % k, Nat.mod_lt t (by omega)⟩))
  have hdlt : d < k := (j - i).isLt
  have hlen : arc.length = d + 1 := by simp [arc]
  have hnd : arc.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have hfin := add_left_cancel (hv_inj hab)
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    rw [Nat.mod_eq_of_lt (by omega : a < k), Nat.mod_eq_of_lt (by omega : b < k)] at hval
    exact hval
  have hch : arc.IsChain Q.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [arc, List.length_map, List.length_range] at ht
    simp only [arc, List.getElem_map, List.getElem_range]
    have hstep : i + (⟨(t + 1) % k, Nat.mod_lt (t + 1) (by omega)⟩ : Fin k) =
        (i + ⟨t % k, Nat.mod_lt t (by omega)⟩) + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Fin.val_add, fin_val_one_of_gt (by omega)]
      dsimp only
      calc (i.val + (t + 1) % k) % k
          = (i.val + (t + 1)) % k := Nat.add_mod_mod _ _ _
        _ = ((i.val + t) + 1) % k := by rw [add_assoc]
        _ = ((i.val + t) % k + 1) % k := (Nat.mod_add_mod _ _ _).symm
        _ = ((i.val + t % k) % k + 1) % k := by rw [Nat.add_mod_mod]
    rw [hstep]
    exact hv_adj (i + ⟨t % k, Nat.mod_lt t (by omega)⟩)
  have hmem : ∀ x ∈ arc, ∃ r : Fin k, x = v r := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact ⟨i + ⟨t % k, Nat.mod_lt t (by omega)⟩, rfl⟩
  have hhd : ∀ h : arc ≠ [], arc.head h = v i := by
    intro h
    rw [List.head_eq_getElem]
    simp only [arc, List.getElem_map, List.getElem_range]
    have h0 : (⟨0 % k, Nat.mod_lt 0 (by omega)⟩ : Fin k) = 0 := Fin.ext (by simp)
    rw [h0, add_zero]
  have hlt : ∀ h : arc ≠ [], arc.getLast h = v j := by
    intro h
    rw [List.getLast_eq_getElem]
    simp only [arc, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_range]
    have hd_cast : (⟨d % k, Nat.mod_lt d (by omega)⟩ : Fin k) = j - i := by
      apply Fin.ext
      dsimp only [d]
      exact Nat.mod_eq_of_lt hdlt
    rw [hd_cast, add_sub_cancel]
  exact ⟨arc, hlen, hnd, hch, hmem, hhd, hlt⟩

private lemma cycle_of_fwd_arc_ext {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j)
    (ext : List W) (hext_ne : ext ≠ []) (hext_nd : ext.Nodup) (hext_ch : ext.IsChain Q.Adj)
    (hext_disj : ∀ x ∈ ext, ∀ r : Fin k, x ≠ v r)
    (h1 : Q.Adj (v j) (ext.head hext_ne))
    (h2 : Q.Adj (ext.getLast hext_ne) (v i)) :
    ∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1 + ext.length := by
  obtain ⟨arc, harc_len, harc_nd, harc_ch, harc_mem, harc_hd, harc_lt⟩ :=
    exists_arc_fwd hk v hv_inj hv_adj i j
  have harc_ne : arc ≠ [] := List.length_pos_iff.mp (by omega)
  have hd_pos : 1 ≤ (j - i).val := by
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  have hext_pos : 1 ≤ ext.length := List.length_pos_iff.mpr hext_ne
  let cyc := arc ++ ext
  have hcyc_len : cyc.length = (j - i).val + 1 + ext.length := by
    simp only [cyc, List.length_append, harc_len]
  have hcyc_nd : cyc.Nodup := by
    rw [List.nodup_append]
    refine ⟨harc_nd, hext_nd, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨r, rfl⟩ := harc_mem a ha
    exact hext_disj (v r) hb r rfl
  have hcyc_ch : cyc.IsChain Q.Adj := by
    refine List.IsChain.append harc_ch hext_ch (fun x hx y hy => ?_)
    have hx' : x = arc.getLast harc_ne := by
      rw [List.getLast?_eq_some_getLast harc_ne] at hx
      exact Option.some.inj hx.symm
    have hy' : y = ext.head hext_ne := by
      rw [List.head?_eq_some_head hext_ne] at hy
      exact Option.some.inj hy.symm
    rw [hx', hy', harc_lt harc_ne]
    exact h1
  have hcyc_cl : ∀ h : cyc ≠ [], Q.Adj (cyc.getLast h) (cyc.head h) := by
    intro h
    have hlast : cyc.getLast h = ext.getLast hext_ne :=
      List.getLast_append_of_ne_nil _ hext_ne
    have hhead : cyc.head h = arc.head harc_ne :=
      List.head_append_of_ne_nil harc_ne
    rw [hlast, hhead, harc_hd harc_ne]
    exact h2
  obtain ⟨u, c, hc, hlen⟩ := exists_cycle_of_ring cyc (by omega) hcyc_nd hcyc_ch hcyc_cl
  exact ⟨u, c, hc, hlen.trans hcyc_len⟩

private lemma cycle_of_arc_ext {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j)
    (ext : List W) (hext_ne : ext ≠ []) (hext_nd : ext.Nodup) (hext_ch : ext.IsChain Q.Adj)
    (hext_disj : ∀ x ∈ ext, ∀ r : Fin k, x ≠ v r)
    (h1 : Q.Adj (v j) (ext.head hext_ne))
    (h2 : Q.Adj (ext.getLast hext_ne) (v i)) :
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1 + ext.length) ∧
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (i - j).val + 1 + ext.length) := by
  refine ⟨cycle_of_fwd_arc_ext hk v hv_inj hv_adj i j hij ext hext_ne hext_nd hext_ch hext_disj h1 h2, ?_⟩
  have hrev_ne : ext.reverse ≠ [] := by simp [hext_ne]
  have hrev_nd : ext.reverse.Nodup := List.nodup_reverse.mpr hext_nd
  have hrev_ch : ext.reverse.IsChain Q.Adj :=
    List.isChain_reverse.mpr (hext_ch.imp fun _ _ h => h.symm)
  have hrev_disj : ∀ x ∈ ext.reverse, ∀ r : Fin k, x ≠ v r := fun x hx =>
    hext_disj x (List.mem_reverse.mp hx)
  have h1' : Q.Adj (v i) (ext.reverse.head hrev_ne) := by
    rw [List.head_reverse]
    exact h2.symm
  have h2' : Q.Adj (ext.reverse.getLast hrev_ne) (v j) := by
    rw [List.getLast_reverse]
    exact h1.symm
  obtain ⟨u, c, hc, hlen⟩ :=
    cycle_of_fwd_arc_ext hk v hv_inj hv_adj j i hij.symm ext.reverse hrev_ne hrev_nd hrev_ch
      hrev_disj h1' h2'
  exact ⟨u, c, hc, by simpa using hlen⟩

private lemma cycle_of_chord {W : Type*} {Q : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (v : Fin k → W) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, Q.Adj (v i) (v (i + 1)))
    (i j : Fin k) (hij : i ≠ j) (h1 : j ≠ i + 1) (h2 : i ≠ j + 1)
    (hadj : Q.Adj (v i) (v j)) :
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (j - i).val + 1) ∧
    (∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (i - j).val + 1) := by
  have hfwd : ∀ (a b : Fin k), a ≠ b → b ≠ a + 1 → Q.Adj (v b) (v a) →
      ∃ (u : W) (c : Q.Walk u u), c.IsCycle ∧ c.length = (b - a).val + 1 := by
    intro a b hab hba1 hba
    obtain ⟨arc, harc_len, harc_nd, harc_ch, _, harc_hd, harc_lt⟩ :=
      exists_arc_fwd hk v hv_inj hv_adj a b
    have hd_ge2 : 2 ≤ (b - a).val := by
      have hne0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hne1 : b - a ≠ 1 := fun h => hba1 (by rw [← h, add_sub_cancel])
      have h0 : (b - a).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1' : (b - a).val ≠ 1 := fun h => hne1 (Fin.ext (by
        rw [fin_val_one_of_gt (by omega)]; exact h))
      omega
    have hcl : ∀ h : arc ≠ [], Q.Adj (arc.getLast h) (arc.head h) := by
      intro h
      rw [harc_lt h, harc_hd h]
      exact hba
    obtain ⟨u, c, hc, hlen⟩ := exists_cycle_of_ring arc (by omega) harc_nd harc_ch hcl
    exact ⟨u, c, hc, hlen.trans harc_len⟩
  exact ⟨hfwd i j hij h1 hadj.symm, hfwd j i hij.symm h2 hadj⟩

private lemma exists_third_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x a b : W}
    (hdeg : Q.degree x = 3) (hab : a ≠ b) (ha : Q.Adj x a) (hb : Q.Adj x b) :
    ∃ y : W, Q.Adj x y ∧ y ≠ a ∧ y ≠ b ∧ ∀ z, Q.Adj x z → z = a ∨ z = b ∨ z = y := by
  let S := ((Q.neighborFinset x).erase a).erase b
  have ha_mem : a ∈ Q.neighborFinset x := (Q.mem_neighborFinset x a).mpr ha
  have hb_mem : b ∈ (Q.neighborFinset x).erase a :=
    mem_erase.mpr ⟨hab.symm, (Q.mem_neighborFinset x b).mpr hb⟩
  have hcard : S.card = 1 := by
    rw [card_erase_of_mem hb_mem, card_erase_of_mem ha_mem,
      Q.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hy_mem : y ∈ S := by rw [hy]; exact mem_singleton_self y
  have h1 := mem_erase.mp hy_mem
  have h2 := mem_erase.mp h1.2
  have hyb : y ≠ b := h1.1
  have hya : y ≠ a := h2.1
  have hyx : Q.Adj x y := (Q.mem_neighborFinset x y).mp h2.2
  refine ⟨y, hyx, hya, hyb, ?_⟩
  intro z hz
  by_cases hza : z = a
  · exact Or.inl hza
  · by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    · right; right
      have hzS : z ∈ S :=
        mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, (Q.mem_neighborFinset x z).mpr hz⟩⟩
      rw [hy] at hzS
      exact mem_singleton.mp hzS

private lemma exists_two_other_neighbors {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x a : W}
    (hdeg : Q.degree x = 3) (ha : Q.Adj x a) :
    ∃ f : Fin 2 → W, Function.Injective f ∧ (∀ c : Fin 2, Q.Adj x (f c) ∧ f c ≠ a) ∧
      ∀ z, Q.Adj x z → z = a ∨ ∃ c : Fin 2, z = f c := by
  let S := (Q.neighborFinset x).erase a
  have ha_mem : a ∈ Q.neighborFinset x := (Q.mem_neighborFinset x a).mpr ha
  have hcard : S.card = 2 := by
    rw [card_erase_of_mem ha_mem, Q.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨y0, y1, hne, hS⟩ := card_eq_two.mp hcard
  have hy0 : y0 ∈ S := by rw [hS]; simp
  have hy1 : y1 ∈ S := by rw [hS]; simp
  let f : Fin 2 → W := fun c => if c = 0 then y0 else y1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c1 c2 hc
    fin_cases c1 <;> fin_cases c2
    · rfl
    · exact (hne (by simpa [f] using hc)).elim
    · exact (hne (by simpa [f] using hc.symm)).elim
    · rfl
  · intro c
    fin_cases c
    · obtain ⟨h0a, h0x⟩ := mem_erase.mp hy0
      exact ⟨(Q.mem_neighborFinset x y0).mp h0x, h0a⟩
    · obtain ⟨h1a, h1x⟩ := mem_erase.mp hy1
      exact ⟨(Q.mem_neighborFinset x y1).mp h1x, h1a⟩
  · intro z hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have hzS : z ∈ S := mem_erase.mpr ⟨hza, (Q.mem_neighborFinset x z).mpr hz⟩
      rw [hS, mem_insert, mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

private lemma exists_neighbor_outside_of_unique_and_at_most_one
    {W : Type*} [Fintype W] [DecidableEq W]
    {Q : SimpleGraph W} [DecidableRel Q.Adj] {x p : W}
    (hdeg : Q.degree x = 3) (S1 S2 : Finset W)
    (hS1 : ∀ y ∈ S1, Q.Adj x y → y = p)
    (hS2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, Q.Adj x y1 → Q.Adj x y2 → y1 = y2) :
    ∃ y : W, Q.Adj x y ∧ y ∉ S1 ∧ y ∉ S2 := by
  have hc1 : (Q.neighborFinset x ∩ S1).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [mem_inter, Q.mem_neighborFinset] at ha hb
    exact (hS1 a ha.2 ha.1).trans (hS1 b hb.2 hb.1).symm
  have hc2 : (Q.neighborFinset x ∩ S2).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [mem_inter, Q.mem_neighborFinset] at ha hb
    exact hS2 a ha.2 b hb.2 ha.1 hb.1
  have hcu : (Q.neighborFinset x ∩ (S1 ∪ S2)).card ≤ 2 := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (by omega)
  have hpos : 0 < ((Q.neighborFinset x) \ (S1 ∪ S2)).card := by
    have hsplit : (Q.neighborFinset x).card =
        ((Q.neighborFinset x) \ (S1 ∪ S2)).card + (Q.neighborFinset x ∩ (S1 ∪ S2)).card := by
      rw [add_comm]
      exact (card_inter_add_card_sdiff _ _).symm
    rw [Q.card_neighborFinset_eq_degree, hdeg] at hsplit
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  rw [mem_sdiff, Q.mem_neighborFinset, mem_union, not_or] at hy
  exact ⟨y, hy.1, hy.2.1, hy.2.2⟩

private lemma fin_add_one_ne_sub_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i + 1 ≠ i - 1 := by
  intro h
  have h1 : (i + 1) + 1 = i := by
    have := congrArg (· + 1) h
    rwa [sub_add_cancel] at this
  have h2 : (i.val + 2) % k = i.val := by
    have hv := congrArg Fin.val h1
    rw [Fin.val_add, Fin.val_add, fin_val_one_of_gt (by omega), Nat.mod_add_mod] at hv
    exact hv
  have hi : i.val < k := i.isLt
  by_cases hlt : i.val + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at h2
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

/- Section 2: C_5 case (at least 60 vertices) -/

theorem cubic_c5_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc5 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 5) :
    60 ≤ Fintype.card W := by
  classical
  obtain ⟨v0, c0, hc0, hc0_len⟩ := hc5
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_ring_of_cycle hc0 hc0_len (by omega)
  -- No chords on C_5 (any chord gives a C_3)
  have hv_no_chord : ∀ i j : Fin 5, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → ¬ Q.Adj (v i) (v j) := by
    intro i j hij h1 h2 hadj
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_chord (by omega) v hv_inj hv_adj i j hij h1 h2 hadj
    have hsum := fin_sub_add_sub hij
    have hf1 := (hforb _ c1 hc1).1
    have hf2 := (hforb _ c2 hc2).1
    have hd1 : (j - i).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hd2 : (i - j).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h))
    have hd1' : (j - i).val ≠ 1 := fun h => h1 (by
      have : j - i = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    have hd2' : (i - j).val ≠ 1 := fun h => h2 (by
      have : i - j = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    omega
  -- Layer 1: u i is the unique neighbor of v i outside {v(i+1), v(i-1)}
  have hu_ex : ∀ i : Fin 5, ∃ y : W, Q.Adj (v i) y ∧ y ≠ v (i + 1) ∧ y ≠ v (i - 1) ∧
      ∀ z, Q.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = y := by
    intro i
    have hne : v (i + 1) ≠ v (i - 1) := fun h => fin_add_one_ne_sub_one (by omega) i (hv_inj h)
    have hprev : Q.Adj (v i) (v (i - 1)) := by
      have := hv_adj (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    exact exists_third_neighbor (hdeg (v i)) hne (hv_adj i) hprev
  let u : Fin 5 → W := fun i => (hu_ex i).choose
  have hu_adj : ∀ i : Fin 5, Q.Adj (v i) (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_ne_succ : ∀ i : Fin 5, u i ≠ v (i + 1) := fun i => (hu_ex i).choose_spec.2.1
  have hu_ne_pred : ∀ i : Fin 5, u i ≠ v (i - 1) := fun i => (hu_ex i).choose_spec.2.2.1
  have hu_disj0 : ∀ i r : Fin 5, u i ≠ v r := by
    intro i r hir
    have hadj : Q.Adj (v i) (v r) := hir ▸ hu_adj i
    have hne : i ≠ r := fun h => Q.irrefl (h ▸ hadj)
    have h1 : r ≠ i + 1 := fun h => hu_ne_succ i (hir.trans (congrArg v h))
    have h2 : i ≠ r + 1 := fun h => hu_ne_pred i (hir.trans (congrArg v (by
      rw [h, add_sub_cancel_right])))
    exact hv_no_chord i r hne h1 h2 hadj
  have hu_no_other_v : ∀ i j : Fin 5, Q.Adj (u i) (v j) → i = j := by
    intro i j hadj
    by_contra hij
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u i] (by simp) (by simp) (by simp)
        (fun x hx r => by simp only [List.mem_singleton] at hx; subst hx; exact hu_disj0 i r)
        (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_singleton] at hl1 hl2
    omega
  have hu_inj : Function.Injective u := by
    intro i j hij
    exact hu_no_other_v i j (hij ▸ (hu_adj j).symm)
  have hu_indep : ∀ i j : Fin 5, ¬ Q.Adj (u i) (u j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => Q.irrefl (h ▸ hadj)
    have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
    have hnd : [u j, u i].Nodup := by simp [hne_u]
    have hch : [u j, u i].IsChain Q.Adj := by simp [hadj.symm]
    have hdisj : ∀ x ∈ [u j, u i], ∀ r : Fin 5, x ≠ v r := by
      intro x hx r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu_disj0 j r
      · exact hu_disj0 i r
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, u i] (by simp) hnd hch hdisj
        (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    omega
  -- Layer 2: w i a (2 neighbors of u i other than v i)
  have hw_ex : ∀ i : Fin 5, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, Q.Adj (u i) (f a) ∧ f a ≠ v i) ∧
      ∀ y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = f a :=
    fun i => exists_two_other_neighbors (hdeg (u i)) (hu_adj i).symm
  let w : Fin 5 → Fin 2 → W := fun i => (hw_ex i).choose
  have hw_inj_same : ∀ i : Fin 5, Function.Injective (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_adj : ∀ i a, Q.Adj (u i) (w i a) := fun i a => ((hw_ex i).choose_spec.2.1 a).1
  have hw_ne_v : ∀ i a, w i a ≠ v i := fun i a => ((hw_ex i).choose_spec.2.1 a).2
  have hw_cover : ∀ i y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = w i a :=
    fun i => (hw_ex i).choose_spec.2.2
  have hw_disj0 : ∀ i a r, w i a ≠ v r := by
    intro i a r hEq
    have hri := hu_no_other_v i r (hEq ▸ hw_adj i a)
    exact hw_ne_v i a (hEq.trans (congrArg v hri.symm))
  have hw_disj1 : ∀ i a r, w i a ≠ u r := by
    intro i a r hEq
    exact hu_indep i r (hEq ▸ hw_adj i a)
  have hw_inj : ∀ i a j b, w i a = w j b → i = j ∧ a = b := by
    intro i a j b hEq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hw_inj_same i hEq⟩
    · have hnd : [u j, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a j).symm, fun h => hij (hu_inj h).symm⟩, hw_disj1 i a i⟩
      have hch : [u j, w i a, u i].IsChain Q.Adj := by
        simp [hEq ▸ hw_adj j b, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w i a, u i] (by simp) hnd hch
          hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_indep : ∀ i a j b, ¬ Q.Adj (w i a) (w j b) := by
    intro i a j b hadj
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h => Q.irrefl (h ▸ hadj)
      have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
      have hnd : [u i, w i a, w i b].Nodup := by
        simp [Ne.symm (hw_disj1 i a i), Ne.symm (hw_disj1 i b i), hne_w]
      have hch : [u i, w i a, w i b].IsChain Q.Adj := by simp [hw_adj i a, hadj]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [u i, w i a, w i b] (by simp) hnd hch
        (fun _ => by simpa using (hw_adj i b).symm)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨hne_w, hw_disj1 j b i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hadj.symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w j b, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w j b, w i a, u i] (by simp)
          hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_v : ∀ i a r, ¬ Q.Adj (w i a) (v r) := by
    intro i a r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a].Nodup := by
        simp [Ne.symm (hu_disj0 i i), Ne.symm (hw_disj0 i a i), Ne.symm (hw_disj1 i a i)]
      have hch : [v i, u i, w i a].IsChain Q.Adj := by simp [hu_adj i, hw_adj i a]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a] (by simp) hnd hch
        (fun _ => by simpa using hadj)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hnd : [w i a, u i].Nodup := by simp [hw_disj1 i a i]
      have hch : [w i a, u i].IsChain Q.Adj := by simp [(hw_adj i a).symm]
      have hdisj : ∀ x ∈ [w i a, u i], ∀ s : Fin 5, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i r hir [w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_other_u : ∀ i a r, Q.Adj (w i a) (u r) → r = i := by
    intro i a r hadj
    rcases hw_cover r (w i a) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact (hw_disj0 i a r hvEq).elim
    · exact (hw_inj i a r b hwEq).1.symm
  -- Layer 3: z i a c (2 neighbors of w i a other than u i)
  have hz_ex : ∀ i a, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ c : Fin 2, Q.Adj (w i a) (f c) ∧ f c ≠ u i) ∧
      ∀ y, Q.Adj (w i a) y → y = u i ∨ ∃ c : Fin 2, y = f c :=
    fun i a => exists_two_other_neighbors (hdeg (w i a)) (hw_adj i a).symm
  let z : Fin 5 → Fin 2 → Fin 2 → W := fun i a => (hz_ex i a).choose
  have hz_inj_same : ∀ i a, Function.Injective (z i a) := fun i a => (hz_ex i a).choose_spec.1
  have hz_adj : ∀ i a c, Q.Adj (w i a) (z i a c) := fun i a c => ((hz_ex i a).choose_spec.2.1 c).1
  have hz_ne_u : ∀ i a c, z i a c ≠ u i := fun i a c => ((hz_ex i a).choose_spec.2.1 c).2
  have hz_cover : ∀ i a y, Q.Adj (w i a) y → y = u i ∨ ∃ c : Fin 2, y = z i a c :=
    fun i a => (hz_ex i a).choose_spec.2.2
  have hz_disj0 : ∀ i a c r, z i a c ≠ v r := fun i a c r hEq =>
    hw_no_v i a r (hEq ▸ hz_adj i a c)
  have hz_disj1 : ∀ i a c r, z i a c ≠ u r := by
    intro i a c r hEq
    have hri := hw_no_other_u i a r (hEq ▸ hz_adj i a c)
    exact hz_ne_u i a c (hEq.trans (congrArg u hri))
  have hz_disj2 : ∀ i a c j b, z i a c ≠ w j b := fun i a c j b hEq =>
    hw_indep i a j b (hEq ▸ hz_adj i a c)
  have hz_inj : ∀ i a c j b d, z i a c = z j b d → i = j ∧ a = b ∧ c = d := by
    intro i a c j b d hEq
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        exact ⟨rfl, rfl, hz_inj_same i a hEq⟩
      · have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
        have hnd : [u i, w i a, z i a c, w i b].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm, (hw_disj1 i b i).symm⟩,
            ⟨(hz_disj2 i a c i a).symm, hne_w⟩, hz_disj2 i a c i b⟩
        have hch : [u i, w i a, z i a c, w i b].IsChain Q.Adj := by
          simp [hw_adj i a, hz_adj i a c, (hEq ▸ hz_adj i b d).symm]
        obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [u i, w i a, z i a c, w i b]
          (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
        exact ((hforb _ cyc hcyc).2.1 (by simpa using hlen)).elim
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hz_disj1 i a c j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨(hz_disj2 i a c j b).symm, hne_w, hw_disj1 j b i⟩,
          ⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, z i a c, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hEq ▸ hz_adj j b d, (hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w j b, z i a c, w i a, u i], ∀ r : Fin 5, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hz_disj0 i a c r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij [u j, w j b, z i a c, w i a, u i]
          (by simp) hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  -- Neighbors of z i a c in L0 ∪ L1 ∪ L2: only w i a!
  have hz_no_v : ∀ i a c r, ¬ Q.Adj (z i a c) (v r) := by
    intro i a c r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a, z i a c].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hu_disj0 i i).symm, (hw_disj0 i a i).symm, (hz_disj0 i a c i).symm⟩,
          ⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm⟩, (hz_disj2 i a c i a).symm⟩
      have hch : [v i, u i, w i a, z i a c].IsChain Q.Adj := by
        simp [hu_adj i, hw_adj i a, hz_adj i a c]
      obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a, z i a c]
        (by simp) hnd hch (fun _ => by simpa using hadj)
      exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
    · have hnd : [z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        exact ⟨⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩, hw_disj1 i a i⟩
      have hch : [z i a c, w i a, u i].IsChain Q.Adj := by
        simp [(hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [z i a c, w i a, u i], ∀ s : Fin 5, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hz_disj0 i a c s
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i r hir [z i a c, w i a, u i] (by simp)
          hnd hch hdisj (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hz_no_u : ∀ i a c r, ¬ Q.Adj (z i a c) (u r) := by
    intro i a c r hadj
    rcases hw_cover r (z i a c) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact hz_disj0 i a c r hvEq
    · exact hz_disj2 i a c r b hwEq
  have hz_no_other_w : ∀ i a c j b, Q.Adj (z i a c) (w j b) → j = i ∧ b = a := by
    intro i a c j b hadj
    rcases hz_cover j b (z i a c) hadj.symm with huEq | ⟨d, hzEq⟩
    · exact (hz_disj1 i a c j huEq).elim
    · obtain ⟨hij, hab, _⟩ := hz_inj i a c j b d hzEq
      exact ⟨hij.symm, hab.symm⟩
  -- Key unified lemma: any x outside L0 ∪ L1 ∪ L2 has at most one neighbor in L3!
  have hz_unique_nbr : ∀ (x : W),
      (∀ r, x ≠ v r) → (∀ r, x ≠ u r) → (∀ r s, x ≠ w r s) →
      ∀ i a c j b d, Q.Adj x (z i a c) → Q.Adj x (z j b d) →
      i = j ∧ a = b ∧ c = d := by
    intro x hx0 hx1 hx2 i a c j b d hadj1 hadj2
    by_contra hne
    have hxz1 : x ≠ z i a c := fun h => Q.irrefl (h ▸ hadj1)
    have hxz2 : x ≠ z j b d := fun h => Q.irrefl (h ▸ hadj2)
    have hne_z : z i a c ≠ z j b d := fun h => hne (hz_inj i a c j b d h)
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        have hnd : [w i a, z i a c, x, z i a d].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hz_disj2 i a c i a).symm, (hx2 i a).symm, (hz_disj2 i a d i a).symm⟩,
            ⟨hxz1.symm, hne_z⟩, hxz2⟩
        have hch : [w i a, z i a c, x, z i a d].IsChain Q.Adj := by
          simp [hz_adj i a c, hadj1.symm, hadj2]
        obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [w i a, z i a c, x, z i a d]
          (by simp) hnd hch (fun _ => by simpa using (hz_adj i a d).symm)
        exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
      · have hne_w : w i a ≠ w i b := fun h => hab (hw_inj_same i h)
        have hnd : [u i, w i a, z i a c, x, z i b d, w i b].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_nil, and_true, not_or, not_false_eq_true]
          refine ⟨⟨(hw_disj1 i a i).symm, (hz_disj1 i a c i).symm, (hx1 i).symm,
              (hz_disj1 i b d i).symm, (hw_disj1 i b i).symm⟩,
            ⟨(hz_disj2 i a c i a).symm, (hx2 i a).symm, (hz_disj2 i b d i a).symm, hne_w⟩,
            ⟨hxz1.symm, hne_z, hz_disj2 i a c i b⟩,
            ⟨hxz2, hx2 i b⟩,
            hz_disj2 i b d i b⟩
        have hch : [u i, w i a, z i a c, x, z i b d, w i b].IsChain Q.Adj := by
          simp [hw_adj i a, hz_adj i a c, hadj1.symm, hadj2, (hz_adj i b d).symm]
        obtain ⟨_, cyc, hcyc, hlen⟩ :=
          exists_cycle_of_ring [u i, w i a, z i a c, x, z i b d, w i b]
            (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
        exact (hforb _ cyc hcyc).2.2.1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hne_w : w j b ≠ w i a := fun h => hij (hw_inj j b i a h).1.symm
      have hnd : [u j, w j b, z j b d, x, z i a c, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hz_disj1 j b d j).symm, (hx1 j).symm,
            (hz_disj1 i a c j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨(hz_disj2 j b d j b).symm, (hx2 j b).symm, (hz_disj2 i a c j b).symm, hne_w,
            hw_disj1 j b i⟩,
          ⟨hxz2.symm, hne_z.symm, hz_disj2 j b d i a, hz_disj1 j b d i⟩,
          ⟨hxz1, hx2 i a, hx1 i⟩,
          ⟨hz_disj2 i a c i a, hz_disj1 i a c i⟩,
          hw_disj1 i a i⟩
      have hch : [u j, w j b, z j b d, x, z i a c, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hz_adj j b d, hadj2.symm, hadj1, (hz_adj i a c).symm, (hw_adj i a).symm]
      have hdisj : ∀ y ∈ [u j, w j b, z j b d, x, z i a c, w i a, u i], ∀ r : Fin 5, y ≠ v r := by
        intro y hy r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hz_disj0 j b d r
        · exact hx0 r
        · exact hz_disj0 i a c r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext (by omega) v hv_inj hv_adj i j hij
          [u j, w j b, z j b d, x, z i a c, w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  -- Layer 4: each z i a c has a neighbor t i a c outside L0 ∪ L1 ∪ L2 ∪ L3
  let S0 : Finset W := Finset.univ.image v
  let S1 : Finset W := Finset.univ.image u
  let S2 : Finset W := Finset.univ.image (fun p : Fin 5 × Fin 2 => w p.1 p.2)
  let S3 : Finset W := Finset.univ.image (fun p : Fin 5 × Fin 2 × Fin 2 => z p.1 p.2.1 p.2.2)
  have ht_ex : ∀ i a c, ∃ y : W, Q.Adj (z i a c) y ∧
      (∀ r, y ≠ v r) ∧ (∀ r, y ≠ u r) ∧ (∀ j b, y ≠ w j b) ∧ (∀ j b d, y ≠ z j b d) := by
    intro i a c
    have huniq1 : ∀ y ∈ S0 ∪ S1 ∪ S2, Q.Adj (z i a c) y → y = w i a := by
      intro y hy hadj
      simp only [S0, S1, S2, mem_union, mem_image, mem_univ, true_and] at hy
      rcases hy with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨⟨j, b⟩, rfl⟩
      · exact (hz_no_v i a c r hadj).elim
      · exact (hz_no_u i a c r hadj).elim
      · obtain ⟨rfl, rfl⟩ := hz_no_other_w i a c j b hadj
        rfl
    have huniq2 : ∀ y1 ∈ S3, ∀ y2 ∈ S3, Q.Adj (z i a c) y1 → Q.Adj (z i a c) y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 h1 h2
      simp only [S3, mem_image, mem_univ, true_and] at hy1 hy2
      rcases hy1 with ⟨⟨j1, b1, d1⟩, rfl⟩
      rcases hy2 with ⟨⟨j2, b2, d2⟩, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hz_unique_nbr (z i a c) (hz_disj0 i a c) (hz_disj1 i a c)
        (hz_disj2 i a c) j1 b1 d1 j2 b2 d2 h1 h2
      rfl
    obtain ⟨y, hadj, hy1, hy2⟩ := exists_neighbor_outside_of_unique_and_at_most_one
      (hdeg (z i a c)) (S0 ∪ S1 ∪ S2) S3 huniq1 huniq2
    refine ⟨y, hadj, ?_, ?_, ?_, ?_⟩
    · intro r hEq
      exact hy1 (by simp only [S0, mem_union, mem_image, mem_univ, true_and]; exact Or.inl (Or.inl ⟨r, hEq.symm⟩))
    · intro r hEq
      exact hy1 (by simp only [S1, mem_union, mem_image, mem_univ, true_and]; exact Or.inl (Or.inr ⟨r, hEq.symm⟩))
    · intro j b hEq
      exact hy1 (by simp only [S2, mem_union, mem_image, mem_univ, true_and]; exact Or.inr ⟨(j, b), hEq.symm⟩)
    · intro j b d hEq
      exact hy2 (by simp only [S3, mem_image, mem_univ, true_and]; exact ⟨(j, b, d), hEq.symm⟩)
  let t : Fin 5 → Fin 2 → Fin 2 → W := fun i a c => (ht_ex i a c).choose
  have ht_adj : ∀ i a c, Q.Adj (z i a c) (t i a c) := fun i a c => (ht_ex i a c).choose_spec.1
  have ht_disj0 : ∀ i a c r, t i a c ≠ v r := fun i a c => (ht_ex i a c).choose_spec.2.1
  have ht_disj1 : ∀ i a c r, t i a c ≠ u r := fun i a c => (ht_ex i a c).choose_spec.2.2.1
  have ht_disj2 : ∀ i a c j b, t i a c ≠ w j b := fun i a c => (ht_ex i a c).choose_spec.2.2.2.1
  have ht_disj3 : ∀ i a c j b d, t i a c ≠ z j b d := fun i a c => (ht_ex i a c).choose_spec.2.2.2.2
  have ht_inj : ∀ i a c j b d, t i a c = t j b d → i = j ∧ a = b ∧ c = d := by
    intro i a c j b d hEq
    exact hz_unique_nbr (t i a c) (ht_disj0 i a c) (ht_disj1 i a c) (ht_disj2 i a c)
      i a c j b d (ht_adj i a c).symm (hEq ▸ (ht_adj j b d).symm)
  -- Inject 5 + 5 + 10 + 20 + 20 = 60 vertices into W
  let emb : Fin 5 ⊕ Fin 5 ⊕ (Fin 5 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) ⊕ (Fin 5 × Fin 2 × Fin 2) → W
    | Sum.inl i => v i
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => w p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => z p.1 p.2.1 p.2.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => t p.1 p.2.1 p.2.2
  have hemb : Function.Injective emb := by
    rintro (i | i | ⟨i, a⟩ | ⟨i, a, c⟩ | ⟨i, a, c⟩)
      (j | j | ⟨j, b⟩ | ⟨j, b, d⟩ | ⟨j, b, d⟩) h <;> simp only [emb] at h
    · exact congrArg Sum.inl (hv_inj h)
    · exact (hu_disj0 j i h.symm).elim
    · exact (hw_disj0 j b i h.symm).elim
    · exact (hz_disj0 j b d i h.symm).elim
    · exact (ht_disj0 j b d i h.symm).elim
    · exact (hu_disj0 i j h).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hu_inj h)
    · exact (hw_disj1 j b i h.symm).elim
    · exact (hz_disj1 j b d i h.symm).elim
    · exact (ht_disj1 j b d i h.symm).elim
    · exact (hw_disj0 i a j h).elim
    · exact (hw_disj1 i a j h).elim
    · obtain ⟨rfl, rfl⟩ := hw_inj i a j b h; rfl
    · exact (hz_disj2 j b d i a h.symm).elim
    · exact (ht_disj2 j b d i a h.symm).elim
    · exact (hz_disj0 i a c j h).elim
    · exact (hz_disj1 i a c j h).elim
    · exact (hz_disj2 i a c j b h).elim
    · obtain ⟨rfl, rfl, rfl⟩ := hz_inj i a c j b d h; rfl
    · exact (ht_disj3 j b d i a c h.symm).elim
    · exact (ht_disj0 i a c j h).elim
    · exact (ht_disj1 i a c j h).elim
    · exact (ht_disj2 i a c j b h).elim
    · exact (ht_disj3 i a c j b d h).elim
    · obtain ⟨rfl, rfl, rfl⟩ := ht_inj i a c j b d h; rfl
  have hcard := Fintype.card_le_of_injective emb hemb
  simp at hcard
  exact hcard

/- Section 3: Unified C_9 / C_10 cases (at least 54 / 60 vertices) -/

private lemma cubic_ck_order_ge_6k
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    {k : ℕ} [NeZero k] (hk : k = 9 ∨ k = 10)
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧
      (k = 10 → c.length ≠ 9))
    (hck : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = k) :
    6 * k ≤ Fintype.card W := by
  classical
  have hk3 : 3 ≤ k := by omega
  obtain ⟨v0, c0, hc0, hc0_len⟩ := hck
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_ring_of_cycle hc0 hc0_len hk3
  -- No chords on C_k (gives length 3..6)
  have hv_no_chord : ∀ i j : Fin k, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → ¬ Q.Adj (v i) (v j) := by
    intro i j hij h1 h2 hadj
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_chord hk3 v hv_inj hv_adj i j hij h1 h2 hadj
    have hsum := fin_sub_add_sub hij
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    have hd1 : (j - i).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hd2 : (i - j).val ≠ 0 := fun h => hij (sub_eq_zero.mp (Fin.ext h))
    have hd1' : (j - i).val ≠ 1 := fun h => h1 (by
      have : j - i = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    have hd2' : (i - j).val ≠ 1 := fun h => h2 (by
      have : i - j = 1 := Fin.ext (by rw [fin_val_one_of_gt (by omega)]; exact h)
      rw [← this, add_sub_cancel])
    omega
  -- Layer 1: u i
  have hu_ex : ∀ i : Fin k, ∃ y : W, Q.Adj (v i) y ∧ y ≠ v (i + 1) ∧ y ≠ v (i - 1) ∧
      ∀ z, Q.Adj (v i) z → z = v (i + 1) ∨ z = v (i - 1) ∨ z = y := by
    intro i
    have hne : v (i + 1) ≠ v (i - 1) := fun h => fin_add_one_ne_sub_one hk3 i (hv_inj h)
    have hprev : Q.Adj (v i) (v (i - 1)) := by
      have := hv_adj (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    exact exists_third_neighbor (hdeg (v i)) hne (hv_adj i) hprev
  let u : Fin k → W := fun i => (hu_ex i).choose
  have hu_adj : ∀ i : Fin k, Q.Adj (v i) (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_ne_succ : ∀ i : Fin k, u i ≠ v (i + 1) := fun i => (hu_ex i).choose_spec.2.1
  have hu_ne_pred : ∀ i : Fin k, u i ≠ v (i - 1) := fun i => (hu_ex i).choose_spec.2.2.1
  have hu_disj0 : ∀ i r : Fin k, u i ≠ v r := by
    intro i r hir
    have hadj : Q.Adj (v i) (v r) := hir ▸ hu_adj i
    have hne : i ≠ r := fun h => Q.irrefl (h ▸ hadj)
    have h1 : r ≠ i + 1 := fun h => hu_ne_succ i (hir.trans (congrArg v h))
    have h2 : i ≠ r + 1 := fun h => hu_ne_pred i (hir.trans (congrArg v (by
      rw [h, add_sub_cancel_right])))
    exact hv_no_chord i r hne h1 h2 hadj
  have hu_no_other_v : ∀ i j : Fin k, Q.Adj (u i) (v j) → i = j := by
    intro i j hadj
    by_contra hij
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u i] (by simp) (by simp) (by simp)
        (fun x hx r => by simp only [List.mem_singleton] at hx; subst hx; exact hu_disj0 i r)
        (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_singleton] at hl1 hl2
    omega
  have hu_inj : Function.Injective u := fun i j hij => hu_no_other_v i j (hij ▸ (hu_adj j).symm)
  have hu_indep : ∀ i j : Fin k, ¬ Q.Adj (u i) (u j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => Q.irrefl (h ▸ hadj)
    have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
    have hnd : [u j, u i].Nodup := by simp [hne_u]
    have hch : [u j, u i].IsChain Q.Adj := by simp [hadj.symm]
    have hdisj : ∀ x ∈ [u j, u i], ∀ r : Fin k, x ≠ v r := by
      intro x hx r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu_disj0 j r
      · exact hu_disj0 i r
    obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
      cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, u i] (by simp) hnd hch hdisj
        (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
    have hsum := fin_sub_add_sub hij
    have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
    have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
    have hf1 := hforb _ c1 hc1
    have hf2 := hforb _ c2 hc2
    simp only [List.length_cons, List.length_nil] at hl1 hl2
    omega
  -- Layer 2: w i a
  have hw_ex : ∀ i : Fin k, ∃ f : Fin 2 → W, Function.Injective f ∧
      (∀ a : Fin 2, Q.Adj (u i) (f a) ∧ f a ≠ v i) ∧
      ∀ y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = f a :=
    fun i => exists_two_other_neighbors (hdeg (u i)) (hu_adj i).symm
  let w : Fin k → Fin 2 → W := fun i => (hw_ex i).choose
  have hw_inj_same : ∀ i : Fin k, Function.Injective (w i) := fun i => (hw_ex i).choose_spec.1
  have hw_adj : ∀ i a, Q.Adj (u i) (w i a) := fun i a => ((hw_ex i).choose_spec.2.1 a).1
  have hw_ne_v : ∀ i a, w i a ≠ v i := fun i a => ((hw_ex i).choose_spec.2.1 a).2
  have hw_cover : ∀ i y, Q.Adj (u i) y → y = v i ∨ ∃ a : Fin 2, y = w i a :=
    fun i => (hw_ex i).choose_spec.2.2
  have hw_disj0 : ∀ i a r, w i a ≠ v r := by
    intro i a r hEq
    have hri := hu_no_other_v i r (hEq ▸ hw_adj i a)
    exact hw_ne_v i a (hEq.trans (congrArg v hri.symm))
  have hw_disj1 : ∀ i a r, w i a ≠ u r := fun i a r hEq => hu_indep i r (hEq ▸ hw_adj i a)
  have hw_inj : ∀ i a j b, w i a = w j b → i = j ∧ a = b := by
    intro i a j b hEq
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hw_inj_same i hEq⟩
    · have hnd : [u j, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a j).symm, fun h => hij (hu_inj h).symm⟩, hw_disj1 i a i⟩
      have hch : [u j, w i a, u i].IsChain Q.Adj := by
        simp [hEq ▸ hw_adj j b, (hw_adj i a).symm]
      have hdisj : ∀ x ∈ [u j, w i a, u i], ∀ r : Fin k, x ≠ v r := by
        intro x hx r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, w i a, u i] (by simp) hnd hch
          hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      rcases hk with rfl | rfl
      · omega
      · have h9a := hf1.2.2.2.2.2.2.2.2 rfl
        have h9b := hf2.2.2.2.2.2.2.2.2 rfl
        omega
  have hw_no_v : ∀ i a r, ¬ Q.Adj (w i a) (v r) := by
    intro i a r hadj
    by_cases hir : i = r
    · subst hir
      have hnd : [v i, u i, w i a].Nodup := by
        simp [Ne.symm (hu_disj0 i i), Ne.symm (hw_disj0 i a i), Ne.symm (hw_disj1 i a i)]
      have hch : [v i, u i, w i a].IsChain Q.Adj := by simp [hu_adj i, hw_adj i a]
      obtain ⟨_, c, hc, hlen⟩ := exists_cycle_of_ring [v i, u i, w i a] (by simp) hnd hch
        (fun _ => by simpa using hadj)
      exact (hforb _ c hc).1 (by simpa using hlen)
    · have hnd : [w i a, u i].Nodup := by simp [hw_disj1 i a i]
      have hch : [w i a, u i].IsChain Q.Adj := by simp [(hw_adj i a).symm]
      have hdisj : ∀ x ∈ [w i a, u i], ∀ s : Fin k, x ≠ v s := by
        intro x hx s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hw_disj0 i a s
        · exact hu_disj0 i s
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i r hir [w i a, u i] (by simp) hnd hch hdisj
          (by simpa using hadj.symm) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hir
      have hd1 : 1 ≤ (r - i).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - r).val := Nat.pos_of_ne_zero (fun h => hir (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      omega
  have hw_no_other_u : ∀ i a r, Q.Adj (w i a) (u r) → r = i := by
    intro i a r hadj
    rcases hw_cover r (w i a) hadj.symm with hvEq | ⟨b, hwEq⟩
    · exact (hw_disj0 i a r hvEq).elim
    · exact (hw_inj i a r b hwEq).1.symm
  -- Key unified lemma: any x outside L0 ∪ L1 has at most one neighbor in L2!
  have hw_unique_nbr : ∀ (x : W), (∀ r, x ≠ v r) → (∀ r, x ≠ u r) →
      ∀ i a j b, Q.Adj x (w i a) → Q.Adj x (w j b) → i = j ∧ a = b := by
    intro x hx0 hx1 i a j b hadj1 hadj2
    by_contra hne
    have hxw1 : x ≠ w i a := fun h => Q.irrefl (h ▸ hadj1)
    have hxw2 : x ≠ w j b := fun h => Q.irrefl (h ▸ hadj2)
    have hne_w : w i a ≠ w j b := fun h => hne (hw_inj i a j b h)
    by_cases hij : i = j
    · subst hij
      have hnd : [u i, w i a, x, w i b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 i a i).symm, (hx1 i).symm, (hw_disj1 i b i).symm⟩,
          ⟨hxw1.symm, hne_w⟩, hxw2⟩
      have hch : [u i, w i a, x, w i b].IsChain Q.Adj := by
        simp [hw_adj i a, hadj1.symm, hadj2]
      obtain ⟨_, cyc, hcyc, hlen⟩ := exists_cycle_of_ring [u i, w i a, x, w i b]
        (by simp) hnd hch (fun _ => by simpa using (hw_adj i b).symm)
      exact (hforb _ cyc hcyc).2.1 (by simpa using hlen)
    · have hne_u : u j ≠ u i := fun h => hij (hu_inj h).symm
      have hnd : [u j, w j b, x, w i a, u i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        refine ⟨⟨(hw_disj1 j b j).symm, (hx1 j).symm, (hw_disj1 i a j).symm, hne_u⟩,
          ⟨hxw2.symm, hne_w.symm, hw_disj1 j b i⟩,
          ⟨hxw1, hx1 i⟩, hw_disj1 i a i⟩
      have hch : [u j, w j b, x, w i a, u i].IsChain Q.Adj := by
        simp [hw_adj j b, hadj2.symm, hadj1, (hw_adj i a).symm]
      have hdisj : ∀ y ∈ [u j, w j b, x, w i a, u i], ∀ r : Fin k, y ≠ v r := by
        intro y hy r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact hu_disj0 j r
        · exact hw_disj0 j b r
        · exact hx0 r
        · exact hw_disj0 i a r
        · exact hu_disj0 i r
      obtain ⟨⟨_, c1, hc1, hl1⟩, ⟨_, c2, hc2, hl2⟩⟩ :=
        cycle_of_arc_ext hk3 v hv_inj hv_adj i j hij [u j, w j b, x, w i a, u i]
          (by simp) hnd hch hdisj (by simpa using hu_adj j) (by simpa using (hu_adj i).symm)
      have hsum := fin_sub_add_sub hij
      have hd1 : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)).symm)
      have hd2 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero (fun h => hij (sub_eq_zero.mp (Fin.ext h)))
      have hf1 := hforb _ c1 hc1
      have hf2 := hforb _ c2 hc2
      simp only [List.length_cons, List.length_nil] at hl1 hl2
      rcases hk with rfl | rfl
      · omega
      · have h9a := hf1.2.2.2.2.2.2.2.2 rfl
        have h9b := hf2.2.2.2.2.2.2.2.2 rfl
        omega
  -- Layer 3: each w i a has a neighbor z i a outside L0 ∪ L1 ∪ L2
  let S0 : Finset W := Finset.univ.image v
  let S1 : Finset W := Finset.univ.image u
  let S2 : Finset W := Finset.univ.image (fun p : Fin k × Fin 2 => w p.1 p.2)
  have hz_ex : ∀ i a, ∃ y : W, Q.Adj (w i a) y ∧
      (∀ r, y ≠ v r) ∧ (∀ r, y ≠ u r) ∧ (∀ j b, y ≠ w j b) := by
    intro i a
    have huniq1 : ∀ y ∈ S0 ∪ S1, Q.Adj (w i a) y → y = u i := by
      intro y hy hadj
      simp only [S0, S1, mem_union, mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact (hw_no_v i a r hadj).elim
      · rw [hw_no_other_u i a r hadj]
    have huniq2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, Q.Adj (w i a) y1 → Q.Adj (w i a) y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 h1 h2
      simp only [S2, mem_image, mem_univ, true_and] at hy1 hy2
      rcases hy1 with ⟨⟨j1, b1⟩, rfl⟩
      rcases hy2 with ⟨⟨j2, b2⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := hw_unique_nbr (w i a) (hw_disj0 i a) (hw_disj1 i a) j1 b1 j2 b2 h1 h2
      rfl
    obtain ⟨y, hadj, hy1, hy2⟩ := exists_neighbor_outside_of_unique_and_at_most_one
      (hdeg (w i a)) (S0 ∪ S1) S2 huniq1 huniq2
    refine ⟨y, hadj, ?_, ?_, ?_⟩
    · intro r hEq
      exact hy1 (by simp only [S0, mem_union, mem_image, mem_univ, true_and]; exact Or.inl ⟨r, hEq.symm⟩)
    · intro r hEq
      exact hy1 (by simp only [S1, mem_union, mem_image, mem_univ, true_and]; exact Or.inr ⟨r, hEq.symm⟩)
    · intro j b hEq
      exact hy2 (by simp only [S2, mem_image, mem_univ, true_and]; exact ⟨(j, b), hEq.symm⟩)
  let z : Fin k → Fin 2 → W := fun i a => (hz_ex i a).choose
  have hz_adj : ∀ i a, Q.Adj (w i a) (z i a) := fun i a => (hz_ex i a).choose_spec.1
  have hz_disj0 : ∀ i a r, z i a ≠ v r := fun i a => (hz_ex i a).choose_spec.2.1
  have hz_disj1 : ∀ i a r, z i a ≠ u r := fun i a => (hz_ex i a).choose_spec.2.2.1
  have hz_disj2 : ∀ i a j b, z i a ≠ w j b := fun i a => (hz_ex i a).choose_spec.2.2.2
  have hz_inj : ∀ i a j b, z i a = z j b → i = j ∧ a = b := fun i a j b hEq =>
    hw_unique_nbr (z i a) (hz_disj0 i a) (hz_disj1 i a) i a j b
      (hz_adj i a).symm (hEq ▸ (hz_adj j b).symm)
  -- Inject k + k + 2k + 2k = 6k vertices into W
  let emb : Fin k ⊕ Fin k ⊕ (Fin k × Fin 2) ⊕ (Fin k × Fin 2) → W
    | Sum.inl i => v i
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => w p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr p)) => z p.1 p.2
  have hemb : Function.Injective emb := by
    rintro (i | i | ⟨i, a⟩ | ⟨i, a⟩) (j | j | ⟨j, b⟩ | ⟨j, b⟩) h <;> simp only [emb] at h
    · exact congrArg Sum.inl (hv_inj h)
    · exact (hu_disj0 j i h.symm).elim
    · exact (hw_disj0 j b i h.symm).elim
    · exact (hz_disj0 j b i h.symm).elim
    · exact (hu_disj0 i j h).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hu_inj h)
    · exact (hw_disj1 j b i h.symm).elim
    · exact (hz_disj1 j b i h.symm).elim
    · exact (hw_disj0 i a j h).elim
    · exact (hw_disj1 i a j h).elim
    · obtain ⟨rfl, rfl⟩ := hw_inj i a j b h; rfl
    · exact (hz_disj2 j b i a h.symm).elim
    · exact (hz_disj0 i a j h).elim
    · exact (hz_disj1 i a j h).elim
    · exact (hz_disj2 i a j b h).elim
    · obtain ⟨rfl, rfl⟩ := hz_inj i a j b h; rfl
  have hcard := Fintype.card_le_of_injective emb hemb
  simp at hcard
  omega

theorem cubic_c9_order_ge_54
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc9 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 9) :
    54 ≤ Fintype.card W :=
  cubic_ck_order_ge_6k (k := 9) (Or.inl rfl) hdeg
    (fun v c hc => by
      have h := hforb v c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, fun h910 => by omega⟩)
    hc9

theorem cubic_c10_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧
      c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9 ∧ c.length ≠ 11 ∧ c.length ≠ 12)
    (hc10 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 10) :
    60 ≤ Fintype.card W :=
  cubic_ck_order_ge_6k (k := 10) (Or.inr rfl) hdeg
    (fun v c hc => by
      have h := hforb v c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, fun _ => h.2.2.2.2.2.2.1⟩)
    hc10

/- Section 4: Moore depth-5 bound (girth at least 11 implies at least 94 vertices) -/

private lemma no_backtrack_nodup_6 {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (l : List V), l.length ≤ 6 → l.IsChain G.Adj →
      (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c) →
      l.Nodup
  | [] => fun _ _ _ => List.nodup_nil
  | x :: xs => fun hlen hch hnb => by
      have hxs_ch : xs.IsChain G.Adj := List.IsChain.tail hch
      have hxs_nb : ∀ (a b c : V) (pre suf : List V), xs = pre ++ a :: b :: c :: suf → a ≠ c :=
        fun a b c pre suf heq => hnb a b c (x :: pre) suf (by simp [heq])
      have hxs_nd : xs.Nodup :=
        no_backtrack_nodup_6 noShort xs (by simp at hlen; omega) hxs_ch hxs_nb
      rw [List.nodup_cons]
      refine ⟨?_, hxs_nd⟩
      intro hx
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
      cases pre with
      | nil =>
        simp only [List.nil_append] at hch
        exact G.irrefl (List.isChain_cons_cons.mp hch).1
      | cons y rest =>
        cases rest with
        | nil =>
          exact hnb x y x [] suf rfl rfl
        | cons z rest' =>
          let cyc := x :: y :: z :: rest'
          have hcyc_len1 : 3 ≤ cyc.length := by simp [cyc]
          have hcyc_len2 : cyc.length ≤ 10 := by simp [cyc] at *; omega
          have hcyc_nd : cyc.Nodup := by
            have hsub : (y :: z :: rest' ++ [x]).Nodup := by
              have hpre : (y :: z :: rest' ++ x :: suf).Nodup := by simpa using hxs_nd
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
            exact List.IsChain.rel_getLast_head_of_append h1 (by simp [cyc]) (by simp)
          exact noShort cyc hcyc_len1 hcyc_len2 hcyc_nd hcyc_ch hcyc_close

private lemma first_hit {V : Type*} [DecidableEq V] :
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

private lemma two_paths_contradiction_6 {V : Type*} {G : SimpleGraph V}
    (noShort : ∀ l : List V, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain G.Adj →
      (∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) → False) :
    ∀ (n : ℕ) (p q : List V), p.length + q.length ≤ n →
      (hp : p ≠ []) → (hq : q ≠ []) →
      p.length ≤ 6 → q.length ≤ 6 →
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
                exact two_paths_contradiction_6 noShort n (x :: pss) (x :: qss)
                  (by simp at hsum ⊢; omega) (by simp) (by simp)
                  (by simp at hpl ⊢; omega) (by simp at hql ⊢; omega)
                  (List.nodup_cons.mp hpnd).2 (List.nodup_cons.mp hqnd).2
                  (List.IsChain.tail hpch) (List.IsChain.tail hqch)
                  rfl hlt' hne'
              · have hex : ∃ w ∈ x :: pss, w ∈ y :: qss := by
                  refine ⟨(x :: pss).getLast (by simp), List.getLast_mem _, ?_⟩
                  have : (x :: pss).getLast (by simp) = (y :: qss).getLast (by simp) := by
                    simpa [List.getLast_cons] using hlt
                  rw [this]
                  exact List.getLast_mem _
                obtain ⟨pre1, w, suf1, hp_eq, hw_in, hdisj⟩ := first_hit (x :: pss) (y :: qss) hex
                obtain ⟨pre2, suf2, hq_eq⟩ := List.append_of_mem hw_in
                let seg1 := a :: pre1
                let seg2 := pre2 ++ [w]
                let cyc := seg1 ++ seg2.reverse
                have hseg1_sub : seg1 <+: a :: x :: pss := ⟨w :: suf1, by simp [seg1, hp_eq]⟩
                have hseg2_sub : seg2 <+: y :: qss := ⟨suf2, by simp [seg2, hq_eq]⟩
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
                have hseg1_len : seg1.length ≤ 5 := by
                  have h1 : (a :: (pre1 ++ w :: suf1)).length = (a :: x :: pss).length :=
                    congrArg List.length (congrArg (a :: ·) hp_eq.symm)
                  simp [seg1] at h1 hpl ⊢; omega
                have hseg2_len : seg2.length ≤ 5 := by
                  have h2 : (pre2 ++ w :: suf2).length = (y :: qss).length := by rw [← hq_eq]
                  simp [seg2] at h2 hql ⊢; omega
                have hcyc_len_hi : cyc.length ≤ 10 := by simp [cyc]; omega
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
                have hlink : G.Adj (seg1.getLast (by simp [seg1]))
                    (seg2.reverse.head (by simp [seg2])) := by
                  have hseg2_hd : seg2.reverse.head (by simp [seg2]) = w := by simp [seg2]
                  rw [hseg2_hd]
                  have h1 : (seg1 ++ w :: suf1).IsChain G.Adj := by simpa [seg1, hp_eq] using hpch
                  exact List.IsChain.rel_getLast_head_of_append h1 (by simp [seg1]) (by simp)
                have hcyc_ch : cyc.IsChain G.Adj := by
                  exact List.IsChain.append hseg1_ch hseg2_rev_ch (fun u hu v hv => by
                    have hu' : u = seg1.getLast (by simp [seg1]) := by
                      rw [List.getLast?_eq_some_getLast (by simp [seg1])] at hu
                      exact Option.some.inj hu.symm
                    have hv' : v = seg2.reverse.head (by simp [seg2]) := by
                      rw [List.head?_eq_some_head (by simp [seg2])] at hv
                      exact Option.some.inj hv.symm
                    rw [hu', hv']; exact hlink)
                have hcyc_close : ∀ h : cyc ≠ [], G.Adj (cyc.getLast h) (cyc.head h) := by
                  intro h
                  have hcy_hd : cyc.head h = a := by simp [cyc, seg1]
                  have hcy_lt : cyc.getLast h = y := by
                    rw [List.getLast_append_of_ne_nil _ (by simp [seg2]), List.getLast_reverse]
                    cases pre2 with
                    | nil => simp only [List.nil_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                    | cons z zs => simp only [List.cons_append] at hq_eq; simp [seg2, (List.cons.inj hq_eq).1]
                  rw [hcy_hd, hcy_lt]
                  exact (List.isChain_cons_cons.mp hqch).1.symm
                exact noShort cyc hcyc_len_lo hcyc_len_hi hcyc_nd hcyc_ch hcyc_close

private lemma exists_nbPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V) (cub : ∀ v, G.degree v = 3) :
    ∀ d : ℕ, ∃ S : Finset (List V),
      (∀ l ∈ S,
        l.length = d + 1 ∧ l.IsChain G.Adj ∧
        (∀ h : l ≠ [], l.getLast h = v0) ∧
        (∀ (a b c : V) (pre suf : List V), l = pre ++ a :: b :: c :: suf → a ≠ c)) ∧
      S.card = if d = 0 then 1 else 3 * 2 ^ (d - 1)
  | 0 => by
      refine ⟨{[v0]}, fun l hl => ?_, by simp⟩
      rw [mem_singleton] at hl; subst hl
      refine ⟨rfl, by simp, fun _ => rfl, ?_⟩
      intro a b c pre suf heq
      have := congrArg List.length heq; simp at this; omega
  | 1 => by
      refine ⟨(G.neighborFinset v0).image (fun a => [a, v0]), fun l hl => ?_, ?_⟩
      · rw [mem_image] at hl
        obtain ⟨a, ha, rfl⟩ := hl
        have hadj : G.Adj a v0 := ((G.mem_neighborFinset v0 a).mp ha).symm
        refine ⟨rfl, by simp [hadj], fun _ => rfl, ?_⟩
        intro x y z pre suf heq
        have := congrArg List.length heq; simp at this; omega
      · rw [card_image_of_injective]
        · rw [G.card_neighborFinset_eq_degree, cub v0]; rfl
        · intro a b h; exact (List.cons.inj h).1
  | n + 2 => by
      obtain ⟨prevS, hspec, hcard⟩ := exists_nbPaths G v0 cub (n + 1)
      let step : List V → Finset (List V) := fun l =>
        match l with
        | u :: prev :: rest => ((G.neighborFinset u).erase prev).image (fun x => x :: u :: prev :: rest)
        | _ => ∅
      have hdisj : (prevS : Set (List V)).PairwiseDisjoint step := by
        intro l1 _ l2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        cases l1 with
        | nil => simp [step] at hw1
        | cons u1 r1 =>
          cases r1 with
          | nil => simp [step] at hw1
          | cons p1 t1 =>
            cases l2 with
            | nil => simp [step] at hw2
            | cons u2 r2 =>
              cases r2 with
              | nil => simp [step] at hw2
              | cons p2 t2 =>
                rcases mem_image.mp hw1 with ⟨x1, _, rfl⟩
                rcases mem_image.mp hw2 with ⟨x2, _, heq⟩
                exact hne (List.cons.inj heq).2.symm
      refine ⟨prevS.biUnion step, fun l hl => ?_, ?_⟩
      · rw [mem_biUnion] at hl
        obtain ⟨base, hbase, hl'⟩ := hl
        obtain ⟨blen, bch, blast, bnb⟩ := hspec base hbase
        cases base with
        | nil => simp [step] at hl'
        | cons u rest =>
          cases rest with
          | nil => simp [step] at hl'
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
      · rw [card_biUnion hdisj]
        have heach : ∀ base ∈ prevS, (step base).card = 2 := by
          intro base hbase
          obtain ⟨blen, bch, _, _⟩ := hspec base hbase
          cases base with
          | nil => simp at blen
          | cons u rest =>
            cases rest with
            | nil => simp at blen
            | cons prev tail =>
              simp only [step]
              rw [card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
              have hp : prev ∈ G.neighborFinset u :=
                (G.mem_neighborFinset u prev).mpr (List.isChain_cons_cons.mp bch).1
              rw [card_erase_of_mem hp, G.card_neighborFinset_eq_degree, cub u]
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, hcard]
        have hne1 : n + 1 ≠ 0 := by omega
        have hne2 : n + 2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte, show n + 1 - 1 = n by omega,
          show n + 2 - 1 = n + 1 by omega, pow_succ]
        ring

theorem cubic_girth11_order_ge_94
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hgirth : ∀ (v : W) (c : Q.Walk v v), c.IsCycle → 11 ≤ c.length) :
    94 ≤ Fintype.card W := by
  classical
  have noShort : ∀ l : List W, 3 ≤ l.length → l.length ≤ 10 → l.Nodup → l.IsChain Q.Adj →
      (∀ h : l ≠ [], Q.Adj (l.getLast h) (l.head h)) → False := by
    intro l hlo hhi hnd hch hcl
    obtain ⟨v, c, hc, hlen⟩ := exists_cycle_of_ring l hlo hnd hch hcl
    have := hgirth v c hc
    omega
  obtain ⟨v0⟩ := ‹Nonempty W›
  let nbS : ℕ → Finset (List W) := fun d => (exists_nbPaths Q v0 hdeg d).choose
  have hnbSpec : ∀ d, (∀ l ∈ nbS d,
        l.length = d + 1 ∧ l.IsChain Q.Adj ∧
        (∀ h : l ≠ [], l.getLast h = v0) ∧
        (∀ (a b c : W) (pre suf : List W), l = pre ++ a :: b :: c :: suf → a ≠ c)) ∧
      (nbS d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) :=
    fun d => (exists_nbPaths Q v0 hdeg d).choose_spec
  let S := (Finset.range 6).biUnion nbS
  have hdisj : ((Finset.range 6) : Set ℕ).PairwiseDisjoint nbS := by
    intro i _ j _ hneij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1 := ((hnbSpec i).1 l hl1).1
    have h2 := ((hnbSpec j).1 l hl2).1
    omega
  have hScard : S.card = 94 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ d ∈ Finset.range 6, (nbS d).card =
        ∑ d ∈ Finset.range 6, (if d = 0 then 1 else 3 * 2 ^ (d - 1)) :=
      sum_congr rfl fun d _ => (hnbSpec d).2
    rw [hsum]
    decide
  have hinj : Set.InjOn (fun l : List W => l.headD v0) (S : Set (List W)) := by
    intro p hp q hq heq
    by_contra hne_pq
    obtain ⟨dp, hdp, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨dq, hdq, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨plen, pch, plast, pnb⟩ := (hnbSpec dp).1 p hp'
    obtain ⟨qlen, qch, qlast, qnb⟩ := (hnbSpec dq).1 q hq'
    have hdp6 : dp < 6 := mem_range.mp hdp
    have hdq6 : dq < 6 := mem_range.mp hdq
    have hp_ne : p ≠ [] := List.length_pos_iff.mp (by omega)
    have hq_ne : q ≠ [] := List.length_pos_iff.mp (by omega)
    have hpnd : p.Nodup := no_backtrack_nodup_6 noShort p (by omega) pch pnb
    have hqnd : q.Nodup := no_backtrack_nodup_6 noShort q (by omega) qch qnb
    have hpr_ch : p.reverse.IsChain Q.Adj := List.isChain_reverse.mpr (pch.imp fun _ _ h => h.symm)
    have hqr_ch : q.reverse.IsChain Q.Adj := List.isChain_reverse.mpr (qch.imp fun _ _ h => h.symm)
    have hpr_hd : p.reverse.head (by simp [hp_ne]) = v0 := by rw [List.head_reverse]; exact plast hp_ne
    have hqr_hd : q.reverse.head (by simp [hq_ne]) = v0 := by rw [List.head_reverse]; exact qlast hq_ne
    have hpr_lt : p.reverse.getLast (by simp [hp_ne]) = p.headD v0 := by
      rw [List.getLast_reverse]
      cases p with | nil => exact (hp_ne rfl).elim | cons a as => rfl
    have hqr_lt : q.reverse.getLast (by simp [hq_ne]) = q.headD v0 := by
      rw [List.getLast_reverse]
      cases q with | nil => exact (hq_ne rfl).elim | cons a as => rfl
    exact two_paths_contradiction_6 noShort 12 p.reverse q.reverse
      (by simp [plen, qlen]; omega) (by simp [hp_ne]) (by simp [hq_ne])
      (by simp [plen]; omega) (by simp [qlen]; omega)
      (List.nodup_reverse.mpr hpnd) (List.nodup_reverse.mpr hqnd)
      hpr_ch hqr_ch (hpr_hd.trans hqr_hd.symm) (hpr_lt.trans (heq.trans hqr_lt.symm))
      (fun h => hne_pq (List.reverse_injective h))
  have hle := Finset.card_le_univ (S.image (fun l => l.headD v0))
  rw [Finset.card_image_of_injOn hinj, hScard] at hle
  exact hle

theorem cubic_girth14_order_ge_60
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hgirth : ∀ (v : W) (c : Q.Walk v v), c.IsCycle → 14 ≤ c.length) :
    60 ≤ Fintype.card W := by
  have h94 := cubic_girth11_order_ge_94 hdeg (fun v c hc => by have := hgirth v c hc; omega)
  omega

/- Section 5: Main unconditional lower bound -/

theorem cubic_order_ge_54_of_avoid_34678_11_12
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12) :
    54 ≤ Fintype.card W := by
  by_cases h5 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 5
  · have h60 := cubic_c5_order_ge_60 hdeg hforb h5
    omega
  · push Not at h5
    by_cases h9 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 9
    · exact cubic_c9_order_ge_54 hdeg
        (fun v c hc => by
          have h := hforb v c hc
          exact ⟨h.1, h.2.1, h5 v c hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
        h9
    · push Not at h9
      by_cases h10 : ∃ (v : W) (c : Q.Walk v v), c.IsCycle ∧ c.length = 10
      · have h60 := cubic_c10_order_ge_60 hdeg
          (fun v c hc => by
            have h := hforb v c hc
            exact ⟨h.1, h.2.1, h5 v c hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
              h9 v c hc, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
          h10
        omega
      · push Not at h10
        have h94 := cubic_girth11_order_ge_94 hdeg (fun v c hc => by
          have h3 := isCycle_three_le_length hc
          have h := hforb v c hc
          have hc5 := h5 v c hc
          have hc9 := h9 v c hc
          have hc10 := h10 v c hc
          omega)
        omega

theorem cubic_order_ge_54_of_avoid_34678_11_12_13
    {W : Type*} {Q : SimpleGraph W} [Fintype W] [DecidableRel Q.Adj]
    [Nonempty W]
    (hdeg : ∀ v : W, Q.degree v = 3)
    (hforb : ∀ (v : W) (c : Q.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 6 ∧ c.length ≠ 7 ∧
      c.length ≠ 8 ∧ c.length ≠ 11 ∧ c.length ≠ 12 ∧ c.length ≠ 13) :
    54 ≤ Fintype.card W :=
  cubic_order_ge_54_of_avoid_34678_11_12 hdeg (fun v c hc => by
    have h := hforb v c hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)

end W3ClawFreeCubic162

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

namespace W3DiamFour

private lemma no_cycle4
    {V : Type*} {G : SimpleGraph V}
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    {v0 v1 v2 v3 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) : False := by
  let c : G.Walk v0 v0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  refine hno4 ⟨v0, c, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨(SimpleGraph.Walk.isPath_def _).2 ?_, by simp [c]⟩
  change [v1, v2, v3, v0].Nodup
  have h01' := h01.ne
  have h12' := h12.ne
  have h23' := h23.ne
  have h30' := h30.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma no_cycle8
    {V : Type*} {G : SimpleGraph V}
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnodup : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) : False := by
  let c : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))
  refine hno8 ⟨v0, c, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨(SimpleGraph.Walk.isPath_def _).2 ?_, by simp [c]⟩
  change ([v1, v2, v3, v4, v5, v6, v7] ++ [v0]).Nodup
  exact (List.perm_append_singleton v0 [v1, v2, v3, v4, v5, v6, v7]).nodup_iff.2 hnodup

private lemma no_edge_AB
    {V : Type*} {G : SimpleGraph V}
    {u v a b : V} (huv : G.Adj u v)
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hau : G.Adj u a) (hav : a ≠ v) (hbv : G.Adj v b) (hbu : b ≠ u) :
    ¬ G.Adj a b :=
  fun hab => no_cycle4 hno4 hau hab hbv.symm huv.symm hbu.symm hav

private lemma unique_nbr_in_nbrs
    {V : Type*} {G : SimpleGraph V}
    {u a a1 a2 : V}
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hau : G.Adj u a) (ha1u : G.Adj u a1) (ha2u : G.Adj u a2)
    (ha1 : G.Adj a a1) (ha2 : G.Adj a a2) :
    a1 = a2 := by
  by_contra hne
  exact no_cycle4 hno4 ha1u ha1.symm ha2 ha2u.symm hau.ne hne

private lemma disjoint_outside
    {V : Type*} {G : SimpleGraph V}
    {u v a1 a2 z : V} (huv : G.Adj u v)
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (ha1u : G.Adj u a1) (ha2u : G.Adj u a2) (hne : a1 ≠ a2)
    (h1 : G.Adj a1 z) (h2 : G.Adj a2 z) (hnvz : ¬ G.Adj v z) : False := by
  have huz : u ≠ z := fun h => hnvz (h ▸ huv.symm)
  exact no_cycle4 hno4 ha1u h1 h2.symm ha2u.symm huz hne

private lemma card_outside_ge_two
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {u v a : V} (huv : G.Adj u v)
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hau : G.Adj u a) (hav : a ≠ v) (hda : 4 ≤ G.degree a) :
    2 ≤ (G.neighborFinset a \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
  set S := G.neighborFinset u ∪ G.neighborFinset v
  set I := G.neighborFinset a ∩ S
  have hcard : (G.neighborFinset a \ S).card + I.card = (G.neighborFinset a).card :=
    Finset.card_sdiff_add_card_inter (G.neighborFinset a) S
  have hdeg : (G.neighborFinset a).card = G.degree a := G.card_neighborFinset_eq_degree a
  have huI : u ∈ I := by
    simp only [I, S, Finset.mem_inter, Finset.mem_union, SimpleGraph.mem_neighborFinset]
    exact ⟨hau.symm, Or.inr huv.symm⟩
  have hIe_le : (I.erase u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [I, S, Finset.mem_erase, Finset.mem_inter, Finset.mem_union,
      SimpleGraph.mem_neighborFinset] at hz1 hz2
    have h1u : G.Adj u z1 := by
      rcases hz1.2.2 with h | h
      · exact h
      · exact False.elim (no_edge_AB huv hno4 hau hav h hz1.1 hz1.2.1)
    have h2u : G.Adj u z2 := by
      rcases hz2.2.2 with h | h
      · exact h
      · exact False.elim (no_edge_AB huv hno4 hau hav h hz2.1 hz2.2.1)
    exact unique_nbr_in_nbrs hno4 hau h1u h2u hz1.2.1 hz2.2.1
  have hI_le : I.card ≤ 2 := by
    have he := Finset.card_erase_of_mem huI
    omega
  omega

private lemma card_outside_ge_three
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {u v a : V} (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hau : G.Adj u a) (hav : a ≠ v) (hda : 4 ≤ G.degree a)
    (hno_nbr : ∀ a' : V, G.Adj u a' → a' ≠ v → ¬ G.Adj a a') :
    3 ≤ (G.neighborFinset a \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
  set S := G.neighborFinset u ∪ G.neighborFinset v
  set I := G.neighborFinset a ∩ S
  have hcard : (G.neighborFinset a \ S).card + I.card = (G.neighborFinset a).card :=
    Finset.card_sdiff_add_card_inter (G.neighborFinset a) S
  have hdeg : (G.neighborFinset a).card = G.degree a := G.card_neighborFinset_eq_degree a
  have hI_sub : I ⊆ {u} := by
    intro z hz
    simp only [I, S, Finset.mem_inter, Finset.mem_union, SimpleGraph.mem_neighborFinset] at hz
    simp only [Finset.mem_singleton]
    by_contra hzu
    rcases hz.2 with hzu' | hzv'
    · by_cases hzv : z = v
      · subst hzv
        exact hnontri a ⟨hau, hz.1.symm⟩
      · exact hno_nbr z hzu' hzv hz.1
    · exact no_edge_AB huv hno4 hau hav hzv' hzu hz.1
  have hI_le : I.card ≤ 1 := by
    calc I.card ≤ ({u} : Finset V).card := Finset.card_le_card hI_sub
    _ = 1 := Finset.card_singleton u
  omega

private lemma no_M_matching
    {V : Type*} {G : SimpleGraph V}
    {u v a1 a2 b1 b2 z12 z21 : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    (ha1u : G.Adj u a1) (ha1v : a1 ≠ v)
    (ha2u : G.Adj u a2) (ha2v : a2 ≠ v) (ha12 : a1 ≠ a2)
    (hb1v : G.Adj v b1) (hb1u : b1 ≠ u)
    (hb2v : G.Adj v b2) (hb2u : b2 ≠ u) (hb12 : b1 ≠ b2)
    (hz12_a : G.Adj a1 z12) (hz12_b : G.Adj b2 z12)
    (hz12_nu : ¬ G.Adj u z12) (hz12_nv : ¬ G.Adj v z12)
    (hz21_a : G.Adj a2 z21) (hz21_b : G.Adj b1 z21)
    (hz21_nu : ¬ G.Adj u z21) (hz21_nv : ¬ G.Adj v z21) : False := by
  have hzne : z12 ≠ z21 := fun h =>
    disjoint_outside huv hno4 ha1u ha2u ha12 hz12_a (h ▸ hz21_a) hz12_nv
  have ha1nv : ¬ G.Adj v a1 := fun h => hnontri a1 ⟨ha1u, h⟩
  have ha2nv : ¬ G.Adj v a2 := fun h => hnontri a2 ⟨ha2u, h⟩
  have hb1nu : ¬ G.Adj u b1 := fun h => hnontri b1 ⟨h, hb1v⟩
  have hb2nu : ¬ G.Adj u b2 := fun h => hnontri b2 ⟨h, hb2v⟩
  have huu : ¬ G.Adj u u := G.loopless.irrefl u
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  have hvu : G.Adj v u := huv.symm
  have huvne : u ≠ v := huv.ne
  refine no_cycle8 hno8 ha1u hz12_a hz12_b.symm hb2v.symm hb1v hz21_b hz21_a.symm ha2u.symm ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma no_cross_edges
    {V : Type*} {G : SimpleGraph V}
    {u v a1 a2 b x1 x2 y1 y2 : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    (ha1u : G.Adj u a1) (ha2u : G.Adj u a2) (ha12 : a1 ≠ a2)
    (hbv : G.Adj v b) (hbu : b ≠ u)
    (hx1 : G.Adj a1 x1 ∧ ¬ G.Adj u x1 ∧ ¬ G.Adj v x1)
    (hx2 : G.Adj a2 x2 ∧ ¬ G.Adj u x2 ∧ ¬ G.Adj v x2)
    (hy1 : G.Adj b y1 ∧ ¬ G.Adj u y1 ∧ ¬ G.Adj v y1)
    (hy2 : G.Adj b y2 ∧ ¬ G.Adj u y2 ∧ ¬ G.Adj v y2)
    (hy12 : y1 ≠ y2)
    (hdisj1 : ∀ z : V, ¬ (G.Adj a1 z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hdisj2 : ∀ z : V, ¬ (G.Adj a2 z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hxy1 : G.Adj x1 y1) (hxy2 : G.Adj x2 y2) : False := by
  rcases hx1 with ⟨hx1a, hx1nu, hx1nv⟩
  rcases hx2 with ⟨hx2a, hx2nu, hx2nv⟩
  rcases hy1 with ⟨hy1b, hy1nu, hy1nv⟩
  rcases hy2 with ⟨hy2b, hy2nu, hy2nv⟩
  have hxne : x1 ≠ x2 := fun h =>
    disjoint_outside huv hno4 ha1u ha2u ha12 hx1a (h ▸ hx2a) hx1nv
  have hx1y1 : x1 ≠ y1 := fun h => hdisj1 x1 ⟨hx1a, h ▸ hy1b, hx1nu, hx1nv⟩
  have hx1y2 : x1 ≠ y2 := fun h => hdisj1 x1 ⟨hx1a, h ▸ hy2b, hx1nu, hx1nv⟩
  have hx2y1 : x2 ≠ y1 := fun h => hdisj2 x2 ⟨hx2a, h ▸ hy1b, hx2nu, hx2nv⟩
  have hx2y2 : x2 ≠ y2 := fun h => hdisj2 x2 ⟨hx2a, h ▸ hy2b, hx2nu, hx2nv⟩
  have ha1nv : ¬ G.Adj v a1 := fun h => hnontri a1 ⟨ha1u, h⟩
  have ha2nv : ¬ G.Adj v a2 := fun h => hnontri a2 ⟨ha2u, h⟩
  have hbnu : ¬ G.Adj u b := fun h => hnontri b ⟨h, hbv⟩
  have huu : ¬ G.Adj u u := G.loopless.irrefl u
  have hvu : G.Adj v u := huv.symm
  refine no_cycle8 hno8 hy1b hxy1.symm hx1a.symm ha1u.symm ha2u hx2a hxy2 hy2b.symm ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma common_nbr_of_unmatched
    {V : Type*} {G : SimpleGraph V}
    {u v a b x y : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    (hd3 : ∀ s t : V, ∃ p : G.Walk s t, p.length ≤ 3)
    (hau : G.Adj u a) (hav : a ≠ v)
    (hbv : G.Adj v b) (hbu : b ≠ u)
    (hdisjA : ∀ a' : V, G.Adj u a' → a' ≠ v →
      ∀ z : V, ¬ (G.Adj a' z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hdisjB : ∀ b' : V, G.Adj v b' → b' ≠ u → G.Adj b b' →
      ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b' z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hx : G.Adj a x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x)
    (hy : G.Adj b y ∧ ¬ G.Adj u y ∧ ¬ G.Adj v y)
    (hux : ∀ y' : V, G.Adj b y' → ¬ G.Adj u y' → ¬ G.Adj v y' → ¬ G.Adj x y')
    (huy : ∀ x' : V, G.Adj a x' → ¬ G.Adj u x' → ¬ G.Adj v x' → ¬ G.Adj x' y) :
    ∃ w : V, G.Adj x w ∧ G.Adj w y := by
  obtain ⟨p, hp⟩ := hd3 x y
  match p with
  | .nil =>
    exact False.elim (hdisjA a hau hav x ⟨hx.1, hy.1, hx.2.1, hx.2.2⟩)
  | .cons h1 .nil =>
    exact False.elim (hux y hy.1 hy.2.1 hy.2.2 h1)
  | .cons h1 (.cons h2 .nil) =>
    exact ⟨_, h1, h2⟩
  | .cons h1 (.cons h2 (.cons h3 .nil)) =>
    rename_i w1 w2
    exfalso
    rcases hx with ⟨hxa, hxnu, hxnv⟩
    rcases hy with ⟨hyb, hynu, hynv⟩
    have hxy : x ≠ y := fun h => hdisjA a hau hav x ⟨hxa, h ▸ hyb, hxnu, hxnv⟩
    have hw12 : w1 ≠ w2 := h2.ne
    have hw1x : w1 ≠ x := h1.ne.symm
    have hw2y : w2 ≠ y := h3.ne
    have hw1y : w1 ≠ y := fun h => hux y hyb hynu hynv (h ▸ h1)
    have hw2x : w2 ≠ x := fun h => hux y hyb hynu hynv (h ▸ h3)
    have hw1u : w1 ≠ u := fun h => hxnu (h ▸ h1).symm
    have hw1v : w1 ≠ v := fun h => hxnv (h ▸ h1).symm
    have hw2u : w2 ≠ u := fun h => hynu (h ▸ h3)
    have hw2v : w2 ≠ v := fun h => hynv (h ▸ h3)
    have hw1b : w1 ≠ b := fun h =>
      hdisjA a hau hav x ⟨hxa, (h ▸ h1).symm, hxnu, hxnv⟩
    have hw2a : w2 ≠ a := fun h =>
      hdisjA a hau hav y ⟨h ▸ h3, hyb, hynu, hynv⟩
    have hw1a : w1 ≠ a := by
      rintro rfl
      by_cases hvw2 : G.Adj v w2
      · exact no_edge_AB huv hno4 hau hav hvw2 hw2u h2
      · by_cases huw2 : G.Adj u w2
        · exact hdisjA w2 huw2 hw2v y ⟨h3, hyb, hynu, hynv⟩
        · exact huy w2 h2 huw2 hvw2 h3
    have hw2b : w2 ≠ b := by
      rintro rfl
      by_cases huw1 : G.Adj u w1
      · exact no_edge_AB huv hno4 huw1 hw1v hbv hbu h2
      · by_cases hvw1 : G.Adj v w1
        · exact hdisjB w1 hvw1 hw1u h2.symm x ⟨hxa, h1.symm, hxnu, hxnv⟩
        · exact hux w1 h2.symm huw1 hvw1 h1
    have hanv : ¬ G.Adj v a := fun h => hnontri a ⟨hau, h⟩
    have hbnu : ¬ G.Adj u b := fun h => hnontri b ⟨h, hbv⟩
    have huu : ¬ G.Adj u u := G.loopless.irrefl u
    have hvv : ¬ G.Adj v v := G.loopless.irrefl v
    have hvu : G.Adj v u := huv.symm
    have huvne : u ≠ v := huv.ne
    refine no_cycle8 hno8 hau hxa h1 h2 h3 hyb.symm hbv.symm huv.symm ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor
    all_goals (rintro rfl; contradiction)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp at hp
    omega

private lemma no_cycle8_nbrA
    {V : Type*} {G : SimpleGraph V}
    {u v a a' b x y w : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno8 : ¬ ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = 8)
    (hau : G.Adj u a) (hav : a ≠ v)
    (ha'u : G.Adj u a') (ha'v : a' ≠ v) (haa' : G.Adj a a')
    (hbv : G.Adj v b) (hbu : b ≠ u)
    (hdisjA : ∀ a1 : V, G.Adj u a1 → a1 ≠ v →
      ∀ z : V, ¬ (G.Adj a1 z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hxa : G.Adj a x) (hxnu : ¬ G.Adj u x) (hxnv : ¬ G.Adj v x)
    (hyb : G.Adj b y) (hynu : ¬ G.Adj u y) (hynv : ¬ G.Adj v y)
    (hxw : G.Adj x w) (hwy : G.Adj w y) : False := by
  have hanv : ¬ G.Adj v a := fun h => hnontri a ⟨hau, h⟩
  have ha'nv : ¬ G.Adj v a' := fun h => hnontri a' ⟨ha'u, h⟩
  have hbnu : ¬ G.Adj u b := fun h => hnontri b ⟨h, hbv⟩
  have huu : ¬ G.Adj u u := G.loopless.irrefl u
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  have hvu : G.Adj v u := huv.symm
  have huvne : u ≠ v := huv.ne
  have haa'_ne : a ≠ a' := haa'.ne
  have hxy : x ≠ y := fun h => hdisjA a hau hav x ⟨hxa, h ▸ hyb, hxnu, hxnv⟩
  have hwx : w ≠ x := hxw.ne.symm
  have hwy_ne : w ≠ y := hwy.ne
  have hwu : w ≠ u := fun h => hxnu (h ▸ hxw).symm
  have hwv : w ≠ v := fun h => hxnv (h ▸ hxw).symm
  have hwa : w ≠ a := fun h => hdisjA a hau hav y ⟨h ▸ hwy, hyb, hynu, hynv⟩
  have hwa' : w ≠ a' := fun h => hdisjA a' ha'u ha'v y ⟨h ▸ hwy, hyb, hynu, hynv⟩
  have hwb : w ≠ b := fun h => hdisjA a hau hav x ⟨hxa, (h ▸ hxw).symm, hxnu, hxnv⟩
  refine no_cycle8 hno8 ha'u haa'.symm hxa hxw hwy hyb.symm hbv.symm huv.symm ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma no_cycle8_nbrB
    {V : Type*} {G : SimpleGraph V}
    {u v a b b' x y w : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno8 : ¬ ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = 8)
    (hau : G.Adj u a) (hav : a ≠ v)
    (hbv : G.Adj v b) (hbu : b ≠ u)
    (hb'v : G.Adj v b') (hb'u : b' ≠ u) (hbb' : G.Adj b b')
    (hdisjA : ∀ a1 : V, G.Adj u a1 → a1 ≠ v →
      ∀ z : V, ¬ (G.Adj a1 z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hdisjB : ∀ b1 : V, G.Adj v b1 → b1 ≠ u → G.Adj b b1 →
      ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b1 z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hxa : G.Adj a x) (hxnu : ¬ G.Adj u x) (hxnv : ¬ G.Adj v x)
    (hyb : G.Adj b y) (hynu : ¬ G.Adj u y) (hynv : ¬ G.Adj v y)
    (hxw : G.Adj x w) (hwy : G.Adj w y) : False := by
  have hanv : ¬ G.Adj v a := fun h => hnontri a ⟨hau, h⟩
  have hbnu : ¬ G.Adj u b := fun h => hnontri b ⟨h, hbv⟩
  have hb'nu : ¬ G.Adj u b' := fun h => hnontri b' ⟨h, hb'v⟩
  have huu : ¬ G.Adj u u := G.loopless.irrefl u
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  have hvu : G.Adj v u := huv.symm
  have huvne : u ≠ v := huv.ne
  have hbb'_ne : b ≠ b' := hbb'.ne
  have hxy : x ≠ y := fun h => hdisjA a hau hav x ⟨hxa, h ▸ hyb, hxnu, hxnv⟩
  have hwx : w ≠ x := hxw.ne.symm
  have hwy_ne : w ≠ y := hwy.ne
  have hwu : w ≠ u := fun h => hxnu (h ▸ hxw).symm
  have hwv : w ≠ v := fun h => hxnv (h ▸ hxw).symm
  have hwa : w ≠ a := fun h => hdisjA a hau hav y ⟨h ▸ hwy, hyb, hynu, hynv⟩
  have hwb : w ≠ b := fun h => hdisjA a hau hav x ⟨hxa, (h ▸ hxw).symm, hxnu, hxnv⟩
  have hwb' : w ≠ b' := fun h =>
    hdisjB b' hb'v hb'u hbb' x ⟨hxa, (h ▸ hxw).symm, hxnu, hxnv⟩
  refine no_cycle8 hno8 hau hxa hxw hwy hyb.symm hbb' hb'v.symm huv.symm ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma no_cycle8_two_unmatched
    {V : Type*} {G : SimpleGraph V}
    {u v a b x1 x2 y1 y2 w1 w2 : V}
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = 8)
    (hau : G.Adj u a) (hav : a ≠ v) (hbv : G.Adj v b)
    (hdisjA : ∀ a1 : V, G.Adj u a1 → a1 ≠ v →
      ∀ z : V, ¬ (G.Adj a1 z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hx1a : G.Adj a x1) (hx1nu : ¬ G.Adj u x1) (hx1nv : ¬ G.Adj v x1)
    (hx2a : G.Adj a x2) (hx2nu : ¬ G.Adj u x2) (hx2nv : ¬ G.Adj v x2)
    (hy1b : G.Adj b y1) (hy1nu : ¬ G.Adj u y1) (hy1nv : ¬ G.Adj v y1)
    (hy2b : G.Adj b y2) (hy2nu : ¬ G.Adj u y2) (hy2nv : ¬ G.Adj v y2)
    (hx12 : x1 ≠ x2) (hy12 : y1 ≠ y2)
    (hx1u : ∀ y' : V, G.Adj b y' → ¬ G.Adj u y' → ¬ G.Adj v y' → ¬ G.Adj x1 y')
    (hx2u : ∀ y' : V, G.Adj b y' → ¬ G.Adj u y' → ¬ G.Adj v y' → ¬ G.Adj x2 y')
    (hx1w1 : G.Adj x1 w1) (hw1y1 : G.Adj w1 y1)
    (hx2w2 : G.Adj x2 w2) (hw2y2 : G.Adj w2 y2) : False := by
  have hbnu : ¬ G.Adj u b := fun h => hnontri b ⟨h, hbv⟩
  have hx1y1 : x1 ≠ y1 := fun h => hdisjA a hau hav x1 ⟨hx1a, h ▸ hy1b, hx1nu, hx1nv⟩
  have hx1y2 : x1 ≠ y2 := fun h => hdisjA a hau hav x1 ⟨hx1a, h ▸ hy2b, hx1nu, hx1nv⟩
  have hx2y1 : x2 ≠ y1 := fun h => hdisjA a hau hav x2 ⟨hx2a, h ▸ hy1b, hx2nu, hx2nv⟩
  have hx2y2 : x2 ≠ y2 := fun h => hdisjA a hau hav x2 ⟨hx2a, h ▸ hy2b, hx2nu, hx2nv⟩
  have hw1a : w1 ≠ a := fun h => hdisjA a hau hav y1 ⟨h ▸ hw1y1, hy1b, hy1nu, hy1nv⟩
  have hw2a : w2 ≠ a := fun h => hdisjA a hau hav y2 ⟨h ▸ hw2y2, hy2b, hy2nu, hy2nv⟩
  have hw1b : w1 ≠ b := fun h => hdisjA a hau hav x1 ⟨hx1a, (h ▸ hx1w1).symm, hx1nu, hx1nv⟩
  have hw2b : w2 ≠ b := fun h => hdisjA a hau hav x2 ⟨hx2a, (h ▸ hx2w2).symm, hx2nu, hx2nv⟩
  have hw1x1 : w1 ≠ x1 := hx1w1.ne.symm
  have hw1y1_ne : w1 ≠ y1 := hw1y1.ne
  have hw2x2 : w2 ≠ x2 := hx2w2.ne.symm
  have hw2y2_ne : w2 ≠ y2 := hw2y2.ne
  have hw1x2 : w1 ≠ x2 := fun h => hx2u y1 hy1b hy1nu hy1nv (h ▸ hw1y1)
  have hw1y2 : w1 ≠ y2 := fun h => hx1u y2 hy2b hy2nu hy2nv (h ▸ hx1w1)
  have hw2x1 : w2 ≠ x1 := fun h => hx1u y2 hy2b hy2nu hy2nv (h ▸ hw2y2)
  have hw2y1 : w2 ≠ y1 := fun h => hx2u y1 hy1b hy1nu hy1nv (h ▸ hx2w2)
  have hw12 : w1 ≠ w2 := fun h =>
    no_cycle4 hno4 hx1a hx1w1 (h ▸ hx2w2).symm hx2a.symm hw1a.symm hx12
  refine no_cycle8 hno8 hx1a hx1w1 hw1y1 hy1b.symm hy2b hw2y2.symm hx2w2.symm hx2a.symm ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  repeat' constructor
  all_goals (rintro rfl; contradiction)

private lemma two_matched_in_Yb
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {u v a b : V}
    (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    (hd3 : ∀ s t : V, ∃ p : G.Walk s t, p.length ≤ 3)
    (hau : G.Adj u a) (hav : a ≠ v) (hda : 4 ≤ G.degree a)
    (hbv : G.Adj v b) (hbu : b ≠ u) (hdb : 4 ≤ G.degree b)
    (hdisjA : ∀ a' : V, G.Adj u a' → a' ≠ v →
      ∀ z : V, ¬ (G.Adj a' z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z))
    (hdisjB : ∀ b' : V, G.Adj v b' → b' ≠ u → G.Adj b b' →
      ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b' z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z)) :
    2 ≤ ((G.neighborFinset b \ (G.neighborFinset u ∪ G.neighborFinset v)).filter
      (fun y => ∃ x ∈ G.neighborFinset a \ (G.neighborFinset u ∪ G.neighborFinset v),
        G.Adj x y)).card := by
  classical
  set S := G.neighborFinset u ∪ G.neighborFinset v
  set Xa := G.neighborFinset a \ S
  set Yb := G.neighborFinset b \ S
  set MX := Xa.filter (fun x => ∃ y ∈ Yb, G.Adj x y)
  set MY := Yb.filter (fun y => ∃ x ∈ Xa, G.Adj x y)
  set UX := Xa \ MX
  set UY := Yb \ MY
  have hmemXa : ∀ x : V, x ∈ Xa ↔ G.Adj a x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
    intro x
    simp [Xa, S, SimpleGraph.mem_neighborFinset, not_or]
  have hmemYb : ∀ y : V, y ∈ Yb ↔ G.Adj b y ∧ ¬ G.Adj u y ∧ ¬ G.Adj v y := by
    intro y
    simp [Yb, S, SimpleGraph.mem_neighborFinset, not_or]
  have hXa_ge2 : 2 ≤ Xa.card := card_outside_ge_two huv hno4 hau hav hda
  have hYb_ge2 : 2 ≤ Yb.card := by
    have h := card_outside_ge_two huv.symm hno4 hbv hbu hdb
    rwa [Finset.union_comm] at h
  have hMX_le_MY : MX.card ≤ MY.card := by
    let f : V → V := fun x =>
      if h : ∃ y ∈ Yb, G.Adj x y then h.choose else x
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, MX, Finset.mem_filter] at hx
      have hspec := hx.2.choose_spec
      simp only [Finset.mem_coe, MY, Finset.mem_filter, f, dif_pos hx.2]
      exact ⟨hspec.1, x, hx.1, hspec.2⟩
    · intro x1 hx1 x2 hx2 hfeq
      simp only [Finset.mem_coe, MX, Finset.mem_filter] at hx1 hx2
      simp only [f, dif_pos hx1.2, dif_pos hx2.2] at hfeq
      set y := hx1.2.choose
      have hy : y ∈ Yb := hx1.2.choose_spec.1
      have hx1y : G.Adj x1 y := hx1.2.choose_spec.2
      have hx2y : G.Adj x2 y := hfeq ▸ hx2.2.choose_spec.2
      by_contra hne
      have hx1' := (hmemXa x1).1 hx1.1
      have hx2' := (hmemXa x2).1 hx2.1
      have hy' := (hmemYb y).1 hy
      have hay : a ≠ y := fun h => hy'.2.1 (h ▸ hau)
      exact no_cycle4 hno4 hx1'.1 hx1y hx2y.symm hx2'.1.symm hay hne
  have hMY_le_MX : MY.card ≤ MX.card := by
    let g : V → V := fun y =>
      if h : ∃ x ∈ Xa, G.Adj x y then h.choose else y
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, MY, Finset.mem_filter] at hy
      have hspec := hy.2.choose_spec
      simp only [Finset.mem_coe, MX, Finset.mem_filter, g, dif_pos hy.2]
      exact ⟨hspec.1, y, hy.1, hspec.2⟩
    · intro y1 hy1 y2 hy2 hgeq
      simp only [Finset.mem_coe, MY, Finset.mem_filter] at hy1 hy2
      simp only [g, dif_pos hy1.2, dif_pos hy2.2] at hgeq
      set x := hy1.2.choose
      have hx : x ∈ Xa := hy1.2.choose_spec.1
      have hxy1 : G.Adj x y1 := hy1.2.choose_spec.2
      have hxy2 : G.Adj x y2 := hgeq ▸ hy2.2.choose_spec.2
      by_contra hne
      have hy1' := (hmemYb y1).1 hy1.1
      have hy2' := (hmemYb y2).1 hy2.1
      have hx' := (hmemXa x).1 hx
      have hbx : b ≠ x := fun h => hx'.2.2 (h ▸ hbv)
      exact no_cycle4 hno4 hy1'.1 hxy1.symm hxy2 hy2'.1.symm hbx hne
  have hM_eq : MX.card = MY.card := le_antisymm hMX_le_MY hMY_le_MX
  have hUX_mem : ∀ x ∈ UX,
      (G.Adj a x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x) ∧
      (∀ y' : V, G.Adj b y' → ¬ G.Adj u y' → ¬ G.Adj v y' → ¬ G.Adj x y') := by
    intro x hx
    simp only [UX, MX, Finset.mem_sdiff, Finset.mem_filter, not_and, not_exists] at hx
    refine ⟨(hmemXa x).1 hx.1, ?_⟩
    intro y' h1 h2 h3 hxy
    exact hx.2 hx.1 y' ((hmemYb y').2 ⟨h1, h2, h3⟩) hxy
  have hUY_mem : ∀ y ∈ UY,
      (G.Adj b y ∧ ¬ G.Adj u y ∧ ¬ G.Adj v y) ∧
      (∀ x' : V, G.Adj a x' → ¬ G.Adj u x' → ¬ G.Adj v x' → ¬ G.Adj x' y) := by
    intro y hy
    simp only [UY, MY, Finset.mem_sdiff, Finset.mem_filter, not_and, not_exists] at hy
    refine ⟨(hmemYb y).1 hy.1, ?_⟩
    intro x' h1 h2 h3 hxy
    exact hy.2 hy.1 x' ((hmemXa x').2 ⟨h1, h2, h3⟩) hxy
  have hge2_of_no_both : ¬ (UX.Nonempty ∧ UY.Nonempty) → 2 ≤ MY.card := by
    intro hnb
    by_cases hUX : UX.Nonempty
    · have hUY : UY = ∅ := Finset.not_nonempty_iff_eq_empty.1 (fun h => hnb ⟨hUX, h⟩)
      have hsub : Yb ⊆ MY := Finset.sdiff_eq_empty_iff_subset.1 hUY
      exact le_trans hYb_ge2 (Finset.card_le_card hsub)
    · have hUX' : UX = ∅ := Finset.not_nonempty_iff_eq_empty.1 hUX
      have hsub : Xa ⊆ MX := Finset.sdiff_eq_empty_iff_subset.1 hUX'
      rw [← hM_eq]
      exact le_trans hXa_ge2 (Finset.card_le_card hsub)
  by_cases ha_nbr : ∃ a' : V, G.Adj u a' ∧ a' ≠ v ∧ G.Adj a a'
  · rcases ha_nbr with ⟨a', ha'u, ha'v, haa'⟩
    apply hge2_of_no_both
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨⟨hxa, hxnu, hxnv⟩, hx2⟩ := hUX_mem x hx
    obtain ⟨⟨hyb, hynu, hynv⟩, hy2⟩ := hUY_mem y hy
    obtain ⟨w, hxw, hwy⟩ :=
      common_nbr_of_unmatched huv hnontri hno4 hno8 hd3 hau hav hbv hbu hdisjA hdisjB
        ⟨hxa, hxnu, hxnv⟩ ⟨hyb, hynu, hynv⟩ hx2 hy2
    exact no_cycle8_nbrA huv hnontri hno8 hau hav ha'u ha'v haa' hbv hbu hdisjA
      hxa hxnu hxnv hyb hynu hynv hxw hwy
  · by_cases hb_nbr : ∃ b' : V, G.Adj v b' ∧ b' ≠ u ∧ G.Adj b b'
    · rcases hb_nbr with ⟨b', hb'v, hb'u, hbb'⟩
      apply hge2_of_no_both
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      obtain ⟨⟨hxa, hxnu, hxnv⟩, hx2⟩ := hUX_mem x hx
      obtain ⟨⟨hyb, hynu, hynv⟩, hy2⟩ := hUY_mem y hy
      obtain ⟨w, hxw, hwy⟩ :=
        common_nbr_of_unmatched huv hnontri hno4 hno8 hd3 hau hav hbv hbu hdisjA hdisjB
          ⟨hxa, hxnu, hxnv⟩ ⟨hyb, hynu, hynv⟩ hx2 hy2
      exact no_cycle8_nbrB huv hnontri hno8 hau hav hbv hbu hb'v hb'u hbb' hdisjA hdisjB
        hxa hxnu hxnv hyb hynu hynv hxw hwy
    · push Not at ha_nbr hb_nbr
      have hXa_ge3 : 3 ≤ Xa.card :=
        card_outside_ge_three huv hnontri hno4 hau hav hda ha_nbr
      have hYb_ge3 : 3 ≤ Yb.card := by
        have hnt' : ∀ t : V, ¬ (G.Adj v t ∧ G.Adj u t) := fun t ⟨h1, h2⟩ => hnontri t ⟨h2, h1⟩
        have h := card_outside_ge_three huv.symm hnt' hno4 hbv hbu hdb hb_nbr
        rwa [Finset.union_comm] at h
      by_contra hlt
      have hMY_le1 : MY.card ≤ 1 := by omega
      have hMX_le1 : MX.card ≤ 1 := by omega
      have hUX_gt1 : 1 < UX.card := by
        have hsub : MX ⊆ Xa := Finset.filter_subset _ _
        have hcs : UX.card + (Xa ∩ MX).card = Xa.card := Finset.card_sdiff_add_card_inter Xa MX
        have hint : Xa ∩ MX = MX := Finset.inter_eq_right.2 hsub
        rw [hint] at hcs
        omega
      have hUY_gt1 : 1 < UY.card := by
        have hsub : MY ⊆ Yb := Finset.filter_subset _ _
        have hcs : UY.card + (Yb ∩ MY).card = Yb.card := Finset.card_sdiff_add_card_inter Yb MY
        have hint : Yb ∩ MY = MY := Finset.inter_eq_right.2 hsub
        rw [hint] at hcs
        omega
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.1 hUX_gt1
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.1 hUY_gt1
      obtain ⟨⟨hx1a, hx1nu, hx1nv⟩, hx1u⟩ := hUX_mem x1 hx1
      obtain ⟨⟨hx2a, hx2nu, hx2nv⟩, hx2u⟩ := hUX_mem x2 hx2
      obtain ⟨⟨hy1b, hy1nu, hy1nv⟩, hy1u⟩ := hUY_mem y1 hy1
      obtain ⟨⟨hy2b, hy2nu, hy2nv⟩, hy2u⟩ := hUY_mem y2 hy2
      obtain ⟨w1, hx1w1, hw1y1⟩ :=
        common_nbr_of_unmatched huv hnontri hno4 hno8 hd3 hau hav hbv hbu hdisjA hdisjB
          ⟨hx1a, hx1nu, hx1nv⟩ ⟨hy1b, hy1nu, hy1nv⟩ hx1u hy1u
      obtain ⟨w2, hx2w2, hw2y2⟩ :=
        common_nbr_of_unmatched huv hnontri hno4 hno8 hd3 hau hav hbv hbu hdisjA hdisjB
          ⟨hx2a, hx2nu, hx2nv⟩ ⟨hy2b, hy2nu, hy2nv⟩ hx2u hy2u
      exact no_cycle8_two_unmatched hnontri hno4 hno8 hau hav hbv hdisjA
        hx1a hx1nu hx1nv hx2a hx2nu hx2nv hy1b hy1nu hy1nv hy2b hy2nu hy2nv
        hx12 hy12 hx1u hx2u hx1w1 hw1y1 hx2w2 hw2y2

private lemma diam_four_case_B
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (u v : V) (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hdu : 4 ≤ G.degree u) (hdv : 4 ≤ G.degree v)
    (hdu_nbr : ∀ a : V, G.Adj u a → 4 ≤ G.degree a)
    (hdv_nbr : ∀ b : V, G.Adj v b → 4 ≤ G.degree b)
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8)
    (hd3 : ∀ s t : V, ∃ p : G.Walk s t, p.length ≤ 3)
    (hcase : ∃ b0 : V, G.Adj v b0 ∧ b0 ≠ u ∧
      ∀ a b : V, G.Adj u a → a ≠ v → G.Adj v b → b ≠ u → b ≠ b0 →
        ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z)) : False := by
  classical
  rcases hcase with ⟨b0, hb0v, hb0u, hdisj_all⟩
  set A := G.neighborFinset u \ {v}
  set B := G.neighborFinset v \ {u}
  have hA_card : 3 ≤ A.card := by
    have hv : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).2 huv
    have hdeg := G.card_neighborFinset_eq_degree u
    have hcs : A.card + (G.neighborFinset u ∩ {v}).card = (G.neighborFinset u).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset u) {v}
    have hint : G.neighborFinset u ∩ {v} = {v} := Finset.inter_eq_right.2 (by simpa using hv)
    rw [hint, Finset.card_singleton] at hcs
    omega
  have hB_card : 3 ≤ B.card := by
    have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
    have hdeg := G.card_neighborFinset_eq_degree v
    have hcs : B.card + (G.neighborFinset v ∩ {u}).card = (G.neighborFinset v).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset v) {u}
    have hint : G.neighborFinset v ∩ {u} = {u} := Finset.inter_eq_right.2 (by simpa using hu)
    rw [hint, Finset.card_singleton] at hcs
    omega
  have hb0B : b0 ∈ B := by
    simp [B, SimpleGraph.mem_neighborFinset, hb0v, hb0u]
  have hBe_card : 2 ≤ (B.erase b0).card := by
    rw [Finset.card_erase_of_mem hb0B]
    omega
  have hBnbr_le1 : ((B.erase b0) ∩ G.neighborFinset b0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro b1 hb1 b2 hb2
    simp only [B, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
      SimpleGraph.mem_neighborFinset] at hb1 hb2
    exact unique_nbr_in_nbrs hno4 hb0v hb1.1.2.1 hb2.1.2.1 hb1.2 hb2.2
  have hBgood_pos : 1 ≤ ((B.erase b0) \ G.neighborFinset b0).card := by
    have hcs := Finset.card_sdiff_add_card_inter (B.erase b0) (G.neighborFinset b0)
    omega
  obtain ⟨b, hb_mem⟩ := Finset.card_pos.1 (by omega : 0 < ((B.erase b0) \ G.neighborFinset b0).card)
  simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton,
    SimpleGraph.mem_neighborFinset] at hb_mem
  have hbb0 : b ≠ b0 := hb_mem.1.1
  have hbv : G.Adj v b := hb_mem.1.2.1
  have hbu : b ≠ u := hb_mem.1.2.2
  have hnb0b : ¬ G.Adj b0 b := hb_mem.2
  have hdisjA : ∀ a' : V, G.Adj u a' → a' ≠ v →
      ∀ z : V, ¬ (G.Adj a' z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z) :=
    fun a' ha'u ha'v => hdisj_all a' b ha'u ha'v hbv hbu hbb0
  have hdisjB : ∀ a : V, G.Adj u a → a ≠ v →
      ∀ b' : V, G.Adj v b' → b' ≠ u → G.Adj b b' →
        ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b' z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z) := by
    intro a hau hav b' hb'v hb'u hbb'
    have hb'b0 : b' ≠ b0 := fun h => hnb0b (h ▸ hbb'.symm)
    exact hdisj_all a b' hau hav hb'v hb'u hb'b0
  obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
  simp only [A, Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at ha1 ha2
  have hM1 := two_matched_in_Yb huv hnontri hno4 hno8 hd3
    ha1.1 ha1.2 (hdu_nbr a1 ha1.1) hbv hbu (hdv_nbr b hbv) hdisjA (hdisjB a1 ha1.1 ha1.2)
  have hM2 := two_matched_in_Yb huv hnontri hno4 hno8 hd3
    ha2.1 ha2.2 (hdu_nbr a2 ha2.1) hbv hbu (hdv_nbr b hbv) hdisjA (hdisjB a2 ha2.1 ha2.2)
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hM1)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) hM2)
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
    SimpleGraph.mem_neighborFinset, not_or] at hy1 hy2 hy
  rcases hy1 with ⟨⟨hy1b, hy1nu, hy1nv⟩, x1, ⟨hx1a, hx1nu, hx1nv⟩, hx1y1⟩
  rcases hy2 with ⟨⟨hy2b, hy2nu, hy2nv⟩, x1', ⟨hx1'a, hx1'nu, hx1'nv⟩, hx1'y2⟩
  rcases hy with ⟨⟨hyb, hynu, hynv⟩, x2, ⟨hx2a, hx2nu, hx2nv⟩, hx2y⟩
  by_cases hyy1 : y = y1
  · exact no_cross_edges huv hnontri hno4 hno8 ha1.1 ha2.1 ha12 hbv hbu
      ⟨hx1'a, hx1'nu, hx1'nv⟩ ⟨hx2a, hx2nu, hx2nv⟩
      ⟨hy2b, hy2nu, hy2nv⟩ ⟨hyb, hynu, hynv⟩
      (by rw [hyy1]; exact hy12.symm)
      (hdisjA a1 ha1.1 ha1.2) (hdisjA a2 ha2.1 ha2.2) hx1'y2 hx2y
  · exact no_cross_edges huv hnontri hno4 hno8 ha1.1 ha2.1 ha12 hbv hbu
      ⟨hx1a, hx1nu, hx1nv⟩ ⟨hx2a, hx2nu, hx2nv⟩
      ⟨hy1b, hy1nu, hy1nv⟩ ⟨hyb, hynu, hynv⟩
      (Ne.symm hyy1)
      (hdisjA a1 ha1.1 ha1.2) (hdisjA a2 ha2.1 ha2.2) hx1y1 hx2y

theorem diam_four_of_nontri_edge_deg_four
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (u v : V) (huv : G.Adj u v)
    (hnontri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hdu : 4 ≤ G.degree u) (hdv : 4 ≤ G.degree v)
    (hdu_nbr : ∀ a : V, G.Adj u a → 4 ≤ G.degree a)
    (hdv_nbr : ∀ b : V, G.Adj v b → 4 ≤ G.degree b)
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8) :
    ∃ x y : V, ∀ p : G.Walk x y, 4 ≤ p.length := by
  classical
  by_contra h
  push Not at h
  have hd3 : ∀ s t : V, ∃ p : G.Walk s t, p.length ≤ 3 := by
    intro s t
    obtain ⟨p, hp⟩ := h s t
    exact ⟨p, Nat.lt_succ_iff.1 hp⟩
  by_cases hex : ∃ a0 b0 z0 : V,
      G.Adj u a0 ∧ a0 ≠ v ∧ G.Adj v b0 ∧ b0 ≠ u ∧
      G.Adj a0 z0 ∧ G.Adj b0 z0 ∧ ¬ G.Adj u z0 ∧ ¬ G.Adj v z0
  · rcases hex with ⟨a0, b0, z0, ha0u, ha0v, hb0v, hb0u, hz0a, hz0b, hz0nu, hz0nv⟩
    by_cases hcase1 : ∀ a b : V, G.Adj u a → a ≠ v → G.Adj v b → b ≠ u → b ≠ b0 →
        ∀ z : V, ¬ (G.Adj a z ∧ G.Adj b z ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z)
    · exact diam_four_case_B u v huv hnontri hdu hdv hdu_nbr hdv_nbr hno4 hno8 hd3
        ⟨b0, hb0v, hb0u, hcase1⟩
    · push Not at hcase1
      rcases hcase1 with ⟨a1, b1, ha1u, ha1v, hb1v, hb1u, hb1b0, z1, hz1a, hz1b, hz1nu, hz1nv⟩
      have ha1_eq : a1 = a0 := by
        by_contra hne
        exact no_M_matching huv hnontri hno4 hno8
          ha0u ha0v ha1u ha1v (Ne.symm hne)
          hb1v hb1u hb0v hb0u hb1b0
          hz0a hz0b hz0nu hz0nv hz1a hz1b hz1nu hz1nv
      rw [ha1_eq] at hz1a
      have hcase2 : ∀ b a : V, G.Adj v b → b ≠ u → G.Adj u a → a ≠ v → a ≠ a0 →
          ∀ z : V, ¬ (G.Adj b z ∧ G.Adj a z ∧ ¬ G.Adj v z ∧ ¬ G.Adj u z) := by
        intro b a hbv hbu hau hav haa0 z ⟨hzb, hza, hznv, hznu⟩
        by_cases hbb0 : b = b0
        · subst hbb0
          exact no_M_matching huv hnontri hno4 hno8
            ha0u ha0v hau hav (Ne.symm haa0)
            hb0v hb0u hb1v hb1u (Ne.symm hb1b0)
            hz1a hz1b hz1nu hz1nv hza hzb hznu hznv
        · exact no_M_matching huv hnontri hno4 hno8
            ha0u ha0v hau hav (Ne.symm haa0)
            hbv hbu hb0v hb0u hbb0
            hz0a hz0b hz0nu hz0nv hza hzb hznu hznv
      have hnt' : ∀ t : V, ¬ (G.Adj v t ∧ G.Adj u t) := fun t ⟨h1, h2⟩ => hnontri t ⟨h2, h1⟩
      exact diam_four_case_B v u huv.symm hnt' hdv hdu hdv_nbr hdu_nbr hno4 hno8 hd3
        ⟨a0, ha0u, ha0v, hcase2⟩
  · have hB_pos : 0 < (G.neighborFinset v \ {u}).card := by
      have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
      have hdeg := G.card_neighborFinset_eq_degree v
      have hcs := Finset.card_sdiff_add_card_inter (G.neighborFinset v) {u}
      have hint : G.neighborFinset v ∩ {u} = {u} := Finset.inter_eq_right.2 (by simpa using hu)
      rw [hint, Finset.card_singleton] at hcs
      omega
    obtain ⟨b0, hb0⟩ := Finset.card_pos.1 hB_pos
    simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hb0
    exact diam_four_case_B u v huv hnontri hdu hdv hdu_nbr hdv_nbr hno4 hno8 hd3
      ⟨b0, hb0.1, hb0.2, fun a b hau hav hbv hbu _ z ⟨h1, h2, h3, h4⟩ =>
        hex ⟨a, b, z, hau, hav, hbv, hbu, h1, h2, h3, h4⟩⟩

theorem diam_four_of_minDegree_four_nontri
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin4 : 4 ≤ G.minDegree)
    (hnontri : ∃ u v : V, G.Adj u v ∧ ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8) :
    ∃ x y : V, ∀ p : G.Walk x y, 4 ≤ p.length := by
  rcases hnontri with ⟨u, v, huv, hnt⟩
  exact diam_four_of_nontri_edge_deg_four u v huv hnt
    (le_trans hmin4 (G.minDegree_le_degree u))
    (le_trans hmin4 (G.minDegree_le_degree v))
    (fun a _ => le_trans hmin4 (G.minDegree_le_degree a))
    (fun b _ => le_trans hmin4 (G.minDegree_le_degree b))
    hno4 hno8

end W3DiamFour

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V →
    (∀ v : V, G.degree v = 3) →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    32 ≤ Fintype.card V ∧
      ((¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6)) →
        38 ≤ Fintype.card V)) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0) →
    25 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0) →
    23 ≤ Fintype.card V) ∧
  (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    30 ≤ Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, G.degree v = 3 ∨ G.degree v = 4) →
    (∃ v : V, G.degree v = 3) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    ((∀ v : V, G.degree v = 3) → 162 ≤ Fintype.card V) →
    ((∃ v : V, G.degree v = 4) → 27 ≤ Fintype.card V) →
    (∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      3 ≤ Q.minDegree ∧
      Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
      ((∀ v : V, G.degree v = 3) → (∀ B : W, Q.degree B = 3) ∧ 54 ≤ Fintype.card W) ∧
      ((∃ v : V, G.degree v = 4) → (∃ B : W, 4 ≤ Q.degree B) ∧ 6 ≤ Fintype.card W) ∧
      (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
        ∃ R : ℕ, c.length ≤ R ∧
          R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
          ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R))) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    25 ≤ Fintype.card V →
    ((∀ v : V, G.degree v = 3) →
      Even (Fintype.card V) ∧ 32 ≤ Fintype.card V ∧
      ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) → 38 ≤ Fintype.card V) ∧
      ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 9 ≤ c.length) → 46 ≤ Fintype.card V)) →
    ((∃ v : V, 4 ≤ G.degree v) →
      ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) → 29 ≤ Fintype.card V) ∧
      ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 9 ≤ c.length) → 61 ≤ Fintype.card V)) →
    (4 ≤ G.minDegree → ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) →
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
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ u v : V, G.Adj u v ∧ ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)) →
    (∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    23 ≤ Fintype.card V →
    ((∀ v : V, G.degree v = 3) → Even (Fintype.card V) ∧ 30 ≤ Fintype.card V) →
    Fintype.card V + 3 ≤
      4 * (G.edgeFinset.filter (fun e => ¬ ∃ z : V, ∀ w ∈ e, G.Adj w z)).card →
    (4 ≤ G.minDegree → ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length) →
    (∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length) →
    (∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
    (∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 5 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hmin hblock hndiam2
  classical
  by_contra hnopow
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : G.minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  have hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨2, v, c, by decide, hc, by simpa using hl⟩
  have hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨3, v, c, by decide, hc, by simpa using hl⟩
  have hno16 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16 := by
    rintro ⟨v, c, hc, hl⟩; exact hnopow ⟨4, v, c, by decide, hc, by simpa using hl⟩
  have hno4816 : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16 :=
    fun v c hc => ⟨fun h => hno4 ⟨v, c, hc, h⟩, fun h => hno8 ⟨v, c, hc, h⟩, fun h => hno16 ⟨v, c, hc, h⟩⟩
  have hc4 : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q := by
    intro x y p q hxy hxp hyp hxq hyq
    by_contra hpq
    have hnd : ([x, p, y, q] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hxp.ne, hxy, hxq.ne⟩, ⟨hyp.ne.symm, hpq⟩, hyq.ne⟩
    have hch : ([x, p, y, q] : List V).IsChain G.Adj := by simp [hxp, hyp.symm, hyq]
    obtain ⟨v, c, hc, hl⟩ := W3TriContract.walk_isCycle_of_ring (by simp) hnd hch (fun _ => hxq.symm)
    exact hno4 ⟨v, c, hc, by simpa using hl⟩
  have hc4_or : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
    intro a x b y h1 h2 h3 h4
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (hc4 a b x y hab h1 h2.symm h4.symm h3)
  have hdiam3 : ∃ u v : V, ∀ p : G.Walk u v, 3 ≤ p.length := by
    push Not at hndiam2
    obtain ⟨u, v, huv⟩ := hndiam2
    exact ⟨u, v, fun p => by have := huv p; omega⟩
  have hhole5 : ∃ (m : ℕ) (f : Fin m → V), 5 ≤ m ∧ Function.Injective f ∧
      ∀ i j : Fin m, G.Adj (f i) (f j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val :=
    W2HoleP5.exists_hole_ge_five (G := G) (fun v => hmin.trans (G.minDegree_le_degree v)) hno4
  have hp5 : ∃ v0 v1 v2 v3 v4 : V, [v0, v1, v2, v3, v4].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧
      ¬ G.Adj v0 v2 ∧ ¬ G.Adj v0 v3 ∧ ¬ G.Adj v0 v4 ∧
      ¬ G.Adj v1 v3 ∧ ¬ G.Adj v1 v4 ∧ ¬ G.Adj v2 v4 := by
    by_contra hnop5
    exact hno4 (W2HoleP5.c4_of_p5_free (G := G) (fun v => hmin.trans (G.minDegree_le_degree v)) hnop5)
  have hnontri : ∃ u v : V, G.Adj u v ∧ ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t) := by
    by_contra hall
    push Not at hall
    have htri_all : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v := by
      intro u v huv; obtain ⟨w, h1, h2⟩ := hall u v huv; exact ⟨w, h1, h2.symm⟩
    obtain ⟨k, hk2, hcopy⟩ := W3MainTri.main_tri (fun v => hmin.trans (G.minDegree_le_degree v)) hc4_or htri_all
    have h2k : 3 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2; norm_num at this; omega
    obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph h2k hcopy
    exact hnopow ⟨k, v, c, hk2, hc, hl⟩
  have hdiam4 : 4 ≤ G.minDegree → ∃ u v : V, ∀ p : G.Walk u v, 4 ≤ p.length :=
    fun hmin4 => W3DiamFour.diam_four_of_minDegree_four_nontri hmin4 hnontri hno4 hno8
  obtain ⟨hCubTF, hNCTF, hNCGen, hCubTri⟩ := hH1
  by_cases hcf : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c
  · -- Claw-free branch (H2)
    have hdeg34 := W3ClawFreeLocal.clawfree_deg_3_or_4 hmin hc4 hcf
    have hdeg3 := W3ClawFreeLocal.clawfree_deg3_unique_tri hmin hc4 hcf
    have hdeg4 := W3ClawFreeLocal.clawfree_deg4_bowtie hc4 hcf
    have hd3_ex : ∃ v : V, G.degree v = 3 := by
      by_contra hno3
      push Not at hno3
      have hall4 : ∀ v : V, G.degree v = 4 := fun v =>
        (hdeg34 v).resolve_left (hno3 v)
      obtain ⟨u, v, huv, hnt⟩ := hnontri
      obtain ⟨a, b, c, d, _, _, _, _, _, _, hua, hub, huc, hud, hab, hcd, _, _, _, _, hcov⟩ :=
        hdeg4 u (hall4 u)
      rcases hcov v huv with rfl | rfl | rfl | rfl
      · exact hnt b ⟨hub, hab⟩
      · exact hnt a ⟨hua, hab.symm⟩
      · exact hnt d ⟨hud, hcd⟩
      · exact hnt c ⟨huc, hcd.symm⟩
    obtain ⟨W, _, Q, _, hneW, hQmin, hQoe, hQlift, hQcub, hQnc, _, _, _, _, _⟩ :=
      W3ClawFreeQuotient.exists_clawfree_cactus_quotient_ext hc4 hdeg34 hdeg3 hdeg4 hd3_ex hnopow
    have h162_cub : (∀ v : V, G.degree v = 3) → 162 ≤ Fintype.card V := by
      intro hall3
      obtain ⟨hQ3, hV3W, hQforb⟩ := hQcub hall3
      have h54 : 54 ≤ Fintype.card W :=
        W3ClawFreeCubic162.cubic_order_ge_54_of_avoid_34678_11_12_13 hQ3 hQforb
      omega
    have h27_nc : (∃ v : V, G.degree v = 4) → 27 ≤ Fintype.card V :=
      fun h4 => (hQnc h4).2.2.1
    have hQpack : ∃ (W : Type) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
        3 ≤ Q.minDegree ∧
        Fintype.card V + 3 * Fintype.card W = 4 * Q.edgeFinset.card ∧
        ((∀ v : V, G.degree v = 3) → (∀ B : W, Q.degree B = 3) ∧ 54 ≤ Fintype.card W) ∧
        ((∃ v : V, G.degree v = 4) → (∃ B : W, 4 ≤ Q.degree B) ∧ 6 ≤ Fintype.card W) ∧
        (∀ (w : W) (c : Q.Walk w w), c.IsCycle →
          ∃ R : ℕ, c.length ≤ R ∧
            R + 2 * c.length ≤ ∑ i : Fin c.length, Q.degree (c.getVert i.val) ∧
            ∀ k : ℕ, 2 ≤ k → ¬ (c.length + R ≤ 2 ^ k ∧ 2 ^ k ≤ c.length + 2 * R)) := by
      refine ⟨W, inferInstance, Q, inferInstance, hQmin, hQoe, ?_, ?_, hQlift⟩
      · intro hall3
        obtain ⟨hQ3, _, hQforb⟩ := hQcub hall3
        exact ⟨hQ3, W3ClawFreeCubic162.cubic_order_ge_54_of_avoid_34678_11_12_13 hQ3 hQforb⟩
      · intro h4
        obtain ⟨hex4, hW6, _, _, _⟩ := hQnc h4
        exact ⟨hex4, hW6⟩
    obtain ⟨k, w, c, hk5, hc, hl⟩ :=
      hH2 V G hmin hblock hdeg34 hd3_ex hcf hno4816 h162_cub h27_nc hQpack hdiam3 hhole5
    exact hnopow ⟨k, w, c, by omega, hc, hl⟩
  · -- Has a claw! Split on triangle-free (H3) vs has a triangle (H4).
    have hclaw : ∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
      push Not at hcf; exact hcf
    by_cases htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a
    · -- Triangle-free branch (H3)
      have h25 : 25 ≤ Fintype.card V := by
        by_cases hv4 : ∃ v0 : V, 4 ≤ G.degree v0
        · exact hNCTF V G hmin htf hno4816 hv4
        · have hcub : ∀ v : V, G.degree v = 3 := by
            intro v; have h3 := hmin.trans (G.minDegree_le_degree v)
            have hle3 : G.degree v ≤ 3 := by by_contra h4; exact hv4 ⟨v, by omega⟩
            omega
          have h32 := (hCubTF V G hne hcub htf hno4816).1
          omega
      have hcub_info : (∀ v : V, G.degree v = 3) →
          Even (Fintype.card V) ∧ 32 ≤ Fintype.card V ∧
          ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) → 38 ≤ Fintype.card V) ∧
          ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 9 ≤ c.length) → 46 ≤ Fintype.card V) := by
        intro hcub
        obtain ⟨h32, h38_raw⟩ := hCubTF V G hne hcub htf hno4816
        refine ⟨W3BlockAux.even_card_of_cubic hcub, h32, ?_, ?_⟩
        · intro hg7
          refine h38_raw ?_
          rintro ⟨v, c, hc, h5 | h6⟩ <;> have := hg7 v c hc <;> omega
        · intro hg9
          have hnoC : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬ cycleGraph n ⊑ G := by
            intro n hn3 hn8 hcopy
            obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph hn3 hcopy
            have := hg9 v c hc; omega
          exact W3Moore.card_ge_46_of_girth9 G hne hcub htf
            (hnoC 4 (by omega) (by omega)) (hnoC 5 (by omega) (by omega))
            (hnoC 6 (by omega) (by omega)) (hnoC 7 (by omega) (by omega))
            (hnoC 8 (by omega) (by omega))
            (fun l h3 hnd hch hcl => W3PentFlat.cycle_of_ring G l h3 hnd hch hcl)
      have hnc_info : (∃ v : V, 4 ≤ G.degree v) →
          ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) → 29 ≤ Fintype.card V) ∧
          ((∀ (v : V) (c : G.Walk v v), c.IsCycle → 9 ≤ c.length) → 61 ≤ Fintype.card V) :=
        fun hv4 => ⟨fun hg7 => W3TriFreeMoore.noncubic_girth7_card_ge_29 hmin hv4 hg7,
                    fun hg9 => W3TriFreeMoore.noncubic_girth9_card_ge_61 hmin hv4 hg9⟩
      obtain ⟨k, w, c, hk5, hc, hl⟩ :=
        hH3 V G hmin hblock htf hno4816 h25 hcub_info hnc_info hdiam4 hdiam3 hhole5 hp5
      exact hnopow ⟨k, w, c, by omega, hc, hl⟩
    · -- With-triangle & with-claw branch (H4)
      have htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
        push Not at htf; exact htf
      have h23 : 23 ≤ Fintype.card V := by
        by_cases hv4 : ∃ v0 : V, 4 ≤ G.degree v0
        · exact hNCGen V G hmin hno4816 hv4
        · have hcub : ∀ v : V, G.degree v = 3 := by
            intro v; have h3 := hmin.trans (G.minDegree_le_degree v)
            have hle3 : G.degree v ≤ 3 := by by_contra h4; exact hv4 ⟨v, by omega⟩
            omega
          have h30 := hCubTri V G hcub hno4816 htri
          omega
      have hcub_tri : (∀ v : V, G.degree v = 3) → Even (Fintype.card V) ∧ 30 ≤ Fintype.card V :=
        fun hcub => ⟨W3BlockAux.even_card_of_cubic hcub, hCubTri V G hcub hno4816 htri⟩
      have huncov := W3TriDensity.uncovered_lower_bound G hmin hc4 hnopow
      obtain ⟨k, w, c, hk5, hc, hl⟩ :=
        hH4 V G hmin hblock htri hnontri hclaw hno4816 h23 hcub_tri huncov hdiam4 hdiam3 hhole5 hp5
      exact hnopow ⟨k, w, c, by omega, hc, hl⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

