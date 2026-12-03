import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Structural, Quotient, and Layer-3 Order Reduction for C5-Containing 4-Regular Triangles

For any finite connected bridgeless 4-regular C4, C8-free graph H containing a triangle,
a 5-cycle, a claw, diameter at least 4, and no free non-adjacent involution, we lift the
target to k >= 5 (excluding C16), extract an induced P5 from a shortest path of length >= 4,
decompose E(H) into triangle edges T and non-triangle edges U, and split into four branches:
- H1 (bowtie-free, all-triangle): quotienting disjoint triangles yields a connected 6-regular
  quotient Q on m >= 38 vertices (3 | |W|, 114 <= |W|) with unique U-edge lifts and every
  U-cycle of length >= 5 and not a power of 2;
- H2 (bowtie-free, mixed): layer-3 multi-port counting around an isolated triangle gives
  33 <= |W|, plus a connected {4, 6}-regular mixed quotient Q on m >= 12 vertices with
  triangle degree sum >= 16 and every C4 containing a degree-6 vertex;
- H3 (bowtie, all-triangle): T is a triangular cactus with a leaf triangle, simple cactus
  quotient, and layer-3 multi-port counting gives 33 <= |W|;
- H4 (bowtie, mixed): T is a triangular cactus with a leaf triangle, simple cactus quotient,
  and layer-3 multi-port counting gives 33 <= |W|.

This is not a proof of the Erdos-Gyarfas conjecture.
-/

namespace W2QuarticTri
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}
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
end W2QuarticTri

namespace W2LeafTriNoC5
open SimpleGraph Finset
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
private theorem cycle_of_nodup_chain {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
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
theorem copy_cycle_of_nodup_chain {V : Type*} {G : SimpleGraph V} {a : V} {rest : List V}
    (hlen : 2 ≤ rest.length)
    (hnd : (a :: rest).Nodup)
    (hfirst : ∀ hne : rest ≠ [], G.Adj a (rest.head hne))
    (hchain : ∀ i (hi : i + 1 < rest.length), G.Adj rest[i] rest[i + 1])
    (hlast : ∀ hne : rest ≠ [], G.Adj (rest.getLast hne) a) :
    SimpleGraph.cycleGraph (rest.length + 1) ⊑ G := by
  obtain ⟨_, w, hw, hl⟩ := cycle_of_nodup_chain hlen hnd hfirst hchain hlast
  exact W2QuarticTri.copy_of_isCycle (by omega) w hw hl
theorem vertex_trichotomy {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (v : W) :
    (T.degree v = 0 ∧ U.degree v = 4 ∧
      ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) ∨
    (T.degree v = 2 ∧ U.degree v = 2 ∧
      ∃ a b c d : W,
        [a, b, c, d].Nodup ∧
        H.neighborFinset v = {a, b, c, d} ∧
        T.neighborFinset v = {a, b} ∧
        U.neighborFinset v = {c, d} ∧
        H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj a d ∧
        ¬ H.Adj b c ∧ ¬ H.Adj b d ∧ ¬ H.Adj c d) ∨
    (T.degree v = 4 ∧ U.degree v = 0 ∧
      ∃ a b c d : W,
        [a, b, c, d].Nodup ∧
        H.neighborFinset v = {a, b, c, d} ∧
        H.Adj a b ∧ H.Adj c d ∧
        ¬ H.Adj a c ∧ ¬ H.Adj a d ∧ ¬ H.Adj b c ∧ ¬ H.Adj b d) := by
  by_cases htri : ∃ a b : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b
  · obtain ⟨a, b, hva, hvb, hab⟩ := htri
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have ha_mem : a ∈ H.neighborFinset v := (mem_neighborFinset H v a).2 hva
    have hb_mem : b ∈ (H.neighborFinset v).erase a :=
      mem_erase.mpr ⟨hab_ne.symm, (mem_neighborFinset H v b).2 hvb⟩
    set R : Finset W := ((H.neighborFinset v).erase a).erase b
    have hRcard : R.card = 2 := by
      rw [card_erase_of_mem hb_mem, card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, h4 v]
    obtain ⟨c, d, hcd_ne, hReq⟩ := Finset.card_eq_two.mp hRcard
    have hc_R : c ∈ R := by rw [hReq]; simp
    have hd_R : d ∈ R := by rw [hReq]; simp
    have hcb_ne : c ≠ b := (mem_erase.mp hc_R).1
    have hca_ne : c ≠ a := (mem_erase.mp (mem_erase.mp hc_R).2).1
    have hvc : H.Adj v c := (mem_neighborFinset H v c).1 (mem_erase.mp (mem_erase.mp hc_R).2).2
    have hdb_ne : d ≠ b := (mem_erase.mp hd_R).1
    have hda_ne : d ≠ a := (mem_erase.mp (mem_erase.mp hd_R).2).1
    have hvd : H.Adj v d := (mem_neighborFinset H v d).1 (mem_erase.mp (mem_erase.mp hd_R).2).2
    have hnd : [a, b, c, d].Nodup := by
      simp [hab_ne, hca_ne.symm, hda_ne.symm, hcb_ne.symm, hdb_ne.symm, hcd_ne]
    have hNv : H.neighborFinset v = {a, b, c, d} := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · have hxR : x ∈ R := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
            rw [hReq] at hxR
            simp only [mem_insert, mem_singleton] at hxR
            exact Or.inr (Or.inr hxR)
      · rintro (hx | hx | hx | hx) <;> subst hx
        · exact (mem_neighborFinset H v _).2 hva
        · exact (mem_neighborFinset H v _).2 hvb
        · exact (mem_neighborFinset H v _).2 hvc
        · exact (mem_neighborFinset H v _).2 hvd
    have h_no_ac : ¬ H.Adj a c := fun hac => by
      rcases hc4 v b a c hvb hab.symm hac hvc.symm with h | h
      · exact H.ne_of_adj hva h
      · exact hcb_ne h.symm
    have h_no_ad : ¬ H.Adj a d := fun had => by
      rcases hc4 v b a d hvb hab.symm had hvd.symm with h | h
      · exact H.ne_of_adj hva h
      · exact hdb_ne h.symm
    have h_no_bc : ¬ H.Adj b c := fun hbc => by
      rcases hc4 v a b c hva hab hbc hvc.symm with h | h
      · exact H.ne_of_adj hvb h
      · exact hca_ne h.symm
    have h_no_bd : ¬ H.Adj b d := fun hbd => by
      rcases hc4 v a b d hva hab hbd hvd.symm with h | h
      · exact H.ne_of_adj hvb h
      · exact hda_ne h.symm
    by_cases hcd : H.Adj c d
    · right; right
      have hNT : T.neighborFinset v = {a, b, c, d} := by
        ext x
        rw [mem_neighborFinset, hT]
        constructor
        · intro ⟨hvx, _⟩
          have := (mem_neighborFinset H v x).2 hvx
          rwa [hNv] at this
        · intro hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨hva, b, hvb, hab.symm⟩
          · exact ⟨hvb, a, hva, hab⟩
          · exact ⟨hvc, d, hvd, hcd.symm⟩
          · exact ⟨hvd, c, hvc, hcd⟩
      have hNU : U.neighborFinset v = ∅ := by
        ext x
        simp only [mem_neighborFinset, notMem_empty, iff_false, hU]
        rintro ⟨hvx, hnot⟩
        have hx : x ∈ T.neighborFinset v := by
          have := (mem_neighborFinset H v x).2 hvx
          rw [hNv] at this
          rw [hNT]; exact this
        exact hnot ((hT v x).1 ((mem_neighborFinset T v x).1 hx)).2
      have hTd : T.degree v = 4 := by
        rw [← card_neighborFinset_eq_degree, hNT, ← hNv, card_neighborFinset_eq_degree, h4 v]
      have hUd : U.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, hNU, card_empty]
      exact ⟨hTd, hUd, a, b, c, d, hnd, hNv, hab, hcd, h_no_ac, h_no_ad, h_no_bc, h_no_bd⟩
    · right; left
      have hNT : T.neighborFinset v = {a, b} := by
        ext x
        rw [mem_neighborFinset, hT]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvx, w, hvw, hwx⟩
          have hx : x ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v x).2 hvx
          have hw : w ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v w).2 hvw
          simp only [mem_insert, mem_singleton] at hx hw
          rcases hx with rfl | rfl | hx | hx
          · exact Or.inl rfl
          · exact Or.inr rfl
          · subst hx
            rcases hw with rfl | rfl | rfl | rfl
            · exact (h_no_ac hwx).elim
            · exact (h_no_bc hwx).elim
            · exact (H.loopless.irrefl _ hwx).elim
            · exact (hcd hwx.symm).elim
          · subst hx
            rcases hw with rfl | rfl | rfl | rfl
            · exact (h_no_ad hwx).elim
            · exact (h_no_bd hwx).elim
            · exact (hcd hwx).elim
            · exact (H.loopless.irrefl _ hwx).elim
        · rintro (rfl | rfl)
          · exact ⟨hva, b, hvb, hab.symm⟩
          · exact ⟨hvb, a, hva, hab⟩
      have hNU : U.neighborFinset v = {c, d} := by
        ext x
        rw [mem_neighborFinset, hU]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hvx, hnot⟩
          have hx : x ∈ ({a, b, c, d} : Finset W) := by
            rw [← hNv]; exact (mem_neighborFinset H v x).2 hvx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (hnot ⟨b, hvb, hab.symm⟩).elim
          · exact (hnot ⟨a, hva, hab⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (hx | hx) <;> subst hx
          · refine ⟨hvc, ?_⟩
            intro ⟨w, hvw, hwc⟩
            have hcT : x ∈ T.neighborFinset v :=
              (mem_neighborFinset T v x).2 ((hT v x).2 ⟨hvc, w, hvw, hwc⟩)
            rw [hNT] at hcT
            simp only [mem_insert, mem_singleton] at hcT
            rcases hcT with h | h
            · exact hca_ne h
            · exact hcb_ne h
          · refine ⟨hvd, ?_⟩
            intro ⟨w, hvw, hwd⟩
            have hdT : x ∈ T.neighborFinset v :=
              (mem_neighborFinset T v x).2 ((hT v x).2 ⟨hvd, w, hvw, hwd⟩)
            rw [hNT] at hdT
            simp only [mem_insert, mem_singleton] at hdT
            rcases hdT with h | h
            · exact hda_ne h
            · exact hdb_ne h
      have hTd : T.degree v = 2 := by
        rw [← card_neighborFinset_eq_degree, hNT, card_pair hab_ne]
      have hUd : U.degree v = 2 := by
        rw [← card_neighborFinset_eq_degree, hNU, card_pair hcd_ne]
      exact ⟨hTd, hUd, a, b, c, d, hnd, hNv, hNT, hNU, hab,
        h_no_ac, h_no_ad, h_no_bc, h_no_bd, hcd⟩
  · left
    push Not at htri
    have hNT : T.neighborFinset v = ∅ := by
      ext x
      simp only [mem_neighborFinset, notMem_empty, iff_false, hT]
      rintro ⟨hvx, w, hvw, hwx⟩
      exact htri x w hvx hvw hwx.symm
    have hNU : U.neighborFinset v = H.neighborFinset v := by
      ext x
      simp only [mem_neighborFinset, hU]
      exact ⟨And.left, fun hvx => ⟨hvx, fun ⟨w, hvw, hwx⟩ => htri x w hvx hvw hwx.symm⟩⟩
    exact ⟨by rw [← card_neighborFinset_eq_degree, hNT, card_empty],
      by rw [← card_neighborFinset_eq_degree, hNU, card_neighborFinset_eq_degree, h4 v],
      htri⟩
theorem no_cycle_ge_four_in_T_of_no_pow2 {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    (v0 : W) (w0 : T.Walk v0 v0) (hw0 : w0.IsCycle) :
    w0.length = 3 := by
  classical
  by_contra hne3
  have hge4 : 4 ≤ w0.length := by have := hw0.three_le_length; omega
  have hPex : ∃ s : ℕ, 4 ≤ s ∧ ∃ (v : W) (w : T.Walk v v), w.IsCycle ∧ w.length = s :=
    ⟨w0.length, hge4, v0, w0, hw0, rfl⟩
  set s := Nat.find hPex with hs_def
  obtain ⟨hs4, v, w, hw, hwlen⟩ := Nat.find_spec hPex
  rw [← hs_def] at hs4 hwlen
  have hmin : ∀ m : ℕ, 4 ≤ m → (∃ (u : W) (p : T.Walk u u), p.IsCycle ∧ p.length = m) → s ≤ m :=
    fun m hm1 hm2 => Nat.find_min' hPex ⟨hm1, hm2⟩
  let f : Fin s → W := fun i => w.getVert i.val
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
  have hf_step : ∀ i : Fin s, H.Adj (f i) (f (nxt i)) := fun i => ((hT _ _).1 (hf_stepT i)).1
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
    rcases hc4 _ _ _ _ e0 e1 e2 e3 with h | h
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
      let Llist : List W := (List.range L).map (fun t => f ⟨(a.val + t + 1) % s, Nat.mod_lt _ (by omega)⟩)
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
          congr 1; apply Fin.ext; dsimp only; rw [hb, show a.val + (L - 1) + 1 = a.val + L by omega]
        rw [hgl]; exact habT
      obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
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
          rw [show j.val + (s - 2) = i.val + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hji_lt : j.val < i.val := by
            have : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          rw [Nat.mod_eq_of_lt (by omega)] at hd2
          rw [show j.val + (s - 2) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      exact harc_cyc j i (s - 2) (by omega) (le_refl _) hi_eq hij
  have hex_z : ∀ i : Fin s, ∃ z : W, H.Adj (f i) z ∧ H.Adj z (f (nxt i)) :=
    fun i => ((hT _ _).1 (hf_stepT i)).2
  choose z hz_l hz_r using hex_z
  have hz_out : ∀ i j : Fin s, z i ≠ f j := by
    intro i j heq
    have hT1 : T.Adj (f i) (f j) := (hT _ _).2 ⟨heq ▸ hz_l i, f (nxt i), hf_step i, (heq ▸ hz_r i).symm⟩
    have hT2 : T.Adj (f j) (f (nxt i)) := (hT _ _).2 ⟨heq ▸ hz_r i, f i, (heq ▸ hz_l i).symm, hf_step i⟩
    rcases hno_Tchord i j hT1 with rfl | hi_eq
    · exact H.loopless.irrefl _ (heq ▸ hz_r i)
    · rcases hno_Tchord j (nxt i) hT2 with h1 | h2
      · have hji : f i = f (nxt i) := congrArg f (hi_eq.trans h1.symm)
        exact H.loopless.irrefl _ (hji ▸ hf_step i)
      · have hval1 : i.val = (j.val + 1) % s := congrArg Fin.val hi_eq
        have hval2 : j.val = ((i.val + 1) % s + 1) % s := congrArg Fin.val h2
        rw [Nat.mod_add_mod] at hval2
        have hval3 : j.val = (j.val + 3) % s := by
          calc j.val = (i.val + 1 + 1) % s := hval2
            _ = ((j.val + 1) % s + 1 + 1) % s := by rw [hval1]
            _ = (j.val + 3) % s := by
              rw [Nat.add_assoc, Nat.mod_add_mod, show j.val + 1 + (1 + 1) = j.val + 3 by omega]
        by_cases hlt : j.val + 3 < s
        · rw [Nat.mod_eq_of_lt hlt] at hval3; omega
        · rw [show j.val + 3 = (j.val + 3 - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval3; omega
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hT_il : T.Adj (f i) (z i) := (hT _ _).2 ⟨hz_l i, f (nxt i), hf_step i, (hz_r i).symm⟩
    have hT_ir : T.Adj (z i) (f (nxt i)) := (hT _ _).2 ⟨hz_r i, f i, (hz_l i).symm, hf_step i⟩
    have hT_jl : T.Adj (f j) (z i) := (hT _ _).2 ⟨hij ▸ hz_l j, f (nxt j), hf_step j, (hij ▸ hz_r j).symm⟩
    have hT_jr : T.Adj (z i) (f (nxt j)) := (hT _ _).2 ⟨hij ▸ hz_r j, f j, (hij ▸ hz_l j).symm, hf_step j⟩
    by_cases hji : j = nxt i
    · subst hji
      rcases hc4 (f i) (f (nxt i)) (f (nxt (nxt i))) (z i)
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
        rcases hc4 (f j) (f (nxt j)) (f (nxt (nxt j))) (z (nxt j))
            (hf_step j) (hf_step (nxt j)) (hz_r (nxt j)).symm (hij ▸ hz_l j).symm with h | h
        · have hval := congrArg Fin.val (hf_inj h)
          dsimp only [nxt] at hval
          rw [Nat.mod_add_mod] at hval
          by_cases h1 : j.val + 2 < s
          · rw [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt h1] at hval; omega
          · rw [show j.val + 1 + 1 = (j.val + 2 - s) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · exact hz_out (nxt j) (nxt j) h.symm
      ·
        let i1 := nxt i
        let j1 := nxt j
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
          rcases hc4 (f i) (f i1) (f j) (z i) (hf_step i) (hjeq ▸ hf_step i1) (hij ▸ hz_l j) (hz_l i).symm with h | h
          · exact hne (hf_inj h)
          · exact hz_out i i1 h.symm
        have hd_le : d ≤ s - 3 := by
          by_contra hgt
          have hval_i1 : i1.val = (i.val + 1) % s := rfl
          have hd_cases : d = s - 2 ∨ d = s - 1 := by omega
          rcases hd_cases with hd2 | hd1
          ·
            apply hij'; apply Fin.ext; dsimp only [nxt, d] at hd2 ⊢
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
          ·
            apply hne; apply Fin.ext; dsimp only [d] at hd1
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
        let Llist : List W := (List.range (d + 1)).map (fun t => f ⟨(i1.val + t) % s, Nat.mod_lt _ (by omega)⟩)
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
            simp only [Llist, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
            congr 1; apply Fin.ext; rw [hj_eq]; simp
          rw [hgl]; exact hT_jl
        obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_nodup_chain (G := T) (by omega) hndL hfirst hchain hlast
        have hle := hmin (d + 2) (by omega) ⟨u, cyc, hcyc, by rw [hcyclen, hLlen]⟩
        omega
  have hex_pow : ∃ k : ℕ, 3 ≤ k ∧ s ≤ 2 ^ k := by
    refine ⟨max 3 s, le_max_left _ _, ?_⟩
    exact (le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (le_max_right 3 s))
  set k := Nat.find hex_pow with hk_def
  obtain ⟨hk3, hs_le⟩ := Nat.find_spec hex_pow
  rw [← hk_def] at hk3 hs_le
  have hpow_lt : 2 ^ k < 2 * s := by
    by_cases hk_eq3 : k = 3
    · rw [hk_eq3]; omega
    · have hprev : ¬ (3 ≤ k - 1 ∧ s ≤ 2 ^ (k - 1)) := Nat.find_min hex_pow (by omega : k - 1 < k)
      have hlt : 2 ^ (k - 1) < s := by
        by_contra hge
        exact hprev ⟨by omega, by omega⟩
      have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  let r : ℕ := 2 ^ k - s
  have hr_le : r ≤ s := by omega
  let seg (i : Fin s) : List W := if i.val < r then [f i, z i] else [f i]
  let L : List W := (List.finRange s).flatMap seg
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
      have hcard_eq : (Finset.univ.filter fun i : Fin s => i.val < r).card = (Finset.range r).card := by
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
  have hseg_chain : ∀ i : Fin s, (seg i).IsChain H.Adj := by
    intro i; dsimp only [seg]; split_ifs
    · exact List.IsChain.cons_cons (hz_l i) (List.isChain_singleton _)
    · exact List.isChain_singleton _
  have hseg_last_adj : ∀ i : Fin s, H.Adj ((seg i).getLast (hseg_ne i)) (f (nxt i)) := by
    intro i; dsimp only [seg]; split_ifs
    · simpa using hz_r i
    · simpa using hf_step i
  have hpref : ∀ n : ℕ, (hn : n ≤ s) → (hpos : 0 < n) →
      let P := ((List.finRange s).take n).flatMap seg
      ∃ hne : P ≠ [], P.head hne = f ⟨0, by omega⟩ ∧
        P.IsChain H.Adj ∧ H.Adj (P.getLast hne) (f ⟨n % s, Nat.mod_lt _ (by omega)⟩) := by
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
        have htake : (List.finRange s).take (m + 1) = (List.finRange s).take m ++ [⟨m, by omega⟩] := by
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
  cases hL_eq : L with
  | nil => exact (hL_ne hL_eq).elim
  | cons a rest =>
    have hflat_eq : (List.finRange s).flatMap seg = a :: rest := hL_eq
    rw [hL_eq] at hL_len hL_nd
    simp only [hflat_eq] at hL_head hL_chain hL_last
    have ha_eq : a = f ⟨0, by omega⟩ := by simpa using hL_head
    have hrest_len : rest.length + 1 = 2 ^ k := by
      have : rest.length + 1 = s + r := by simpa using hL_len
      omega
    have hrest_ge2 : 2 ≤ rest.length := by omega
    have hfirst : ∀ hne : rest ≠ [], H.Adj a (rest.head hne) := by
      intro hne
      cases rest with
      | nil => exact (hne rfl).elim
      | cons b bs => exact (List.isChain_cons_cons.mp hL_chain).1
    have hchain_rest : ∀ i (hi : i + 1 < rest.length), H.Adj rest[i] rest[i + 1] := by
      have hcr : rest.IsChain H.Adj := (List.isChain_cons.mp hL_chain).2
      exact fun i hi => hcr.getElem i hi
    have hlast_rest : ∀ hne : rest ≠ [], H.Adj (rest.getLast hne) a := by
      intro hne; rw [ha_eq]
      simpa [List.getLast_cons hne, Nat.mod_self] using hL_last
    have hcopy := copy_cycle_of_nodup_chain (G := H) hrest_ge2 hL_nd hfirst hchain_rest hlast_rest
    rw [hrest_len] at hcopy
    exact hnopow k hk3 hcopy
theorem exists_leaf_triangle_of_bowtie_general {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    (hbow : ∃ b : W, T.degree b = 4) :
    ∃ x y z : W,
      H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧
      T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4 := by
  classical
  obtain ⟨b0, hb0⟩ := hbow
  let P : ℕ → Prop := fun L =>
    ∃ (u v : W) (p : T.Walk u v), T.Reachable b0 u ∧ p.IsPath ∧ p.length = L
  have hP4 : P 4 := by
    rcases vertex_trichotomy H T U h4 hc4 hT hU b0 with ⟨h0, _⟩ | ⟨h2, _⟩ |
        ⟨_, _, a, b, c, d, hnd, hNb0, hab, hcd, _, _, _, _⟩
    · omega
    · omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false] at hnd
      obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ := hnd
      have hba : H.Adj b0 a := (mem_neighborFinset H b0 a).1 (by rw [hNb0]; simp)
      have hbb : H.Adj b0 b := (mem_neighborFinset H b0 b).1 (by rw [hNb0]; simp)
      have hbc : H.Adj b0 c := (mem_neighborFinset H b0 c).1 (by rw [hNb0]; simp)
      have hbd : H.Adj b0 d := (mem_neighborFinset H b0 d).1 (by rw [hNb0]; simp)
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
      exact ⟨⟨hab_ne, H.ne_of_adj hba.symm, hac_ne, had_ne⟩,
        ⟨H.ne_of_adj hbb.symm, hbc_ne, hbd_ne⟩,
        ⟨H.ne_of_adj hbc, H.ne_of_adj hbd⟩, hcd_ne⟩
  have hPbound : ∀ L, P L → L ≤ Fintype.card W := by
    rintro L ⟨u, v, p, _, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card W := hp.support_nodup.length_le_card
    have := Walk.length_support p
    omega
  let Lmax := Nat.findGreatest P (Fintype.card W)
  have hLmax_P : P Lmax := Nat.findGreatest_spec (m := 4) (hPbound 4 hP4) hP4
  have hLmax_ge4 : 4 ≤ Lmax := Nat.le_findGreatest (hPbound 4 hP4) hP4
  have hLmax_max : ∀ L, P L → L ≤ Lmax := fun L hL => Nat.le_findGreatest (hPbound L hL) hL
  have hstart_deg2 : ∀ {x y z u : W} (hxy : T.Adj x y) (hyz : T.Adj y z) (rest : T.Walk z u),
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
        have hlen3 := no_cycle_ge_four_in_T_of_no_pow2 H T hc4 hT hnopow q cyc hcyc_is
        have hseg0 : seg.length = 0 := by
          dsimp only [cyc] at hlen3
          simp only [Walk.length_cons] at hlen3
          omega
        have hqz : z = q := Walk.eq_of_length_eq_zero hseg0
        simp [hqz]
    have hdeg_le2 : T.degree x ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact (card_le_card hsub_nbr).trans ((card_insert_le y {z}).trans (by simp))
    have hdeg_pos : 0 < T.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset T x y).2 hxy⟩
    have hdeg_eq2 : T.degree x = 2 := by
      rcases vertex_trichotomy H T U h4 hc4 hT hU x with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h4x, _⟩
      · omega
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
    obtain ⟨hdeg_x, hxz⟩ := hstart_deg2 hxy hyz rest hr0 hp0 hlen0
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
    have hsub3 : ({u0, y, r} : Finset W) ⊆ T.neighborFinset z := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rw [mem_neighborFinset]
      rcases hq with rfl | rfl | rfl
      · exact hxz.symm
      · exact hyz.symm
      · exact hzr
    have hcard3 : ({u0, y, r} : Finset W).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy_ne, hr_ne_x.symm]), card_pair hr_ne_y.symm]
    have hdeg_z_ge3 : 3 ≤ T.degree z := by
      rw [← card_neighborFinset_eq_degree, ← hcard3]
      exact card_le_card hsub3
    have hdeg_z : T.degree z = 4 := by
      rcases vertex_trichotomy H T U h4 hc4 hT hU z with ⟨h0, _⟩ | ⟨h2, _⟩ | ⟨h4z, _⟩
      · omega
      · omega
      · exact h4z
    exact ⟨u0, y, z, ((hT u0 y).1 hxy).1, ((hT y z).1 hyz).1, ((hT u0 z).1 hxz).1.symm,
      hdeg_x, hdeg_y, hdeg_z⟩
end W2LeafTriNoC5

namespace W2CactusQuotient
open SimpleGraph Finset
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
theorem cycle_copy_of_chain
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (L : List W) (hne : L ≠ []) (hlen : L.length = n) (hnd : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast hne) (L.head hne)) :
    cycleGraph n ⊑ H := by
  let f : Fin n → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congrArg Fin.val
      (hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact hchain.getElem i.val (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by
        rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f i = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [f]
        congr 1
        omega
      have h2 : f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L.head hne := by
        rw [List.head_eq_getElem_zero]
        simp only [f, hmod]
      rw [h1, h2]
      exact hwrap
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
private lemma list_chain_of_walk
    {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v) :
    ∃ (L : List W) (hne : L ≠ []),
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
    {W : Type*} {G : SimpleGraph W} :
    ∀ {L : List W} (hne : L ≠ []), L.IsChain G.Adj →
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
    {W : Type*} {R : W → W → Prop} {L : List W} (hch : L.IsChain R) (k : ℕ) :
    (L.take k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt2 : i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_take]
  exact hch.getElem i hlt2
private lemma isChain_drop
    {W : Type*} {R : W → W → Prop} {L : List W} (hch : L.IsChain R) (k : ℕ) :
    (L.drop k).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt : k + i + 1 < L.length := by simp at hi; omega
  simp only [List.getElem_drop]
  have h := hch.getElem (k + i) hlt
  convert h using 2
  omega
private lemma append_chain_list
    {W : Type*} {R : W → W → Prop} {L1 L2 : List W}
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
    {W : Type*} {L : List W} {i : ℕ} (hi : i < L.length)
    (hne : L.take (i + 1) ≠ []) :
    (L.take (i + 1)).getLast hne = L[i]'hi := by
  rw [List.getLast_eq_getElem, List.getElem_take]
  congr 1
  rw [List.length_take_of_le (by omega)]
  omega
private lemma drop_getLast_eq
    {W : Type*} {L : List W} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) (hneL : L ≠ []) :
    (L.drop j).getLast hne = L.getLast hneL := by
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
  congr 1
  rw [List.length_drop]
  omega
private lemma drop_head_eq
    {W : Type*} {L : List W} {j : ℕ} (hj : j < L.length)
    (hne : L.drop j ≠ []) :
    (L.drop j).head hne = L[j]'hj := by
  rw [List.head_eq_getElem_zero, List.getElem_drop]
  congr 1
private lemma take_head_eq
    {W : Type*} {L : List W} {i : ℕ}
    (hne : L.take (i + 1) ≠ []) (hneL : L ≠ []) :
    (L.take (i + 1)).head hne = L.head hneL := by
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
private lemma exists_detour_expanded_chain
    {W : Type*} (H T : SimpleGraph W)
    (hTsub : ∀ a b, T.Adj a b → H.Adj a b)
    (hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {u v : W} (hreach : T.Reachable u v) :
    ∃ r : ℕ, (u ≠ v → 1 ≤ r) ∧ (¬ T.Adj u v → u ≠ v → 2 ≤ r) ∧
      ∀ k : ℕ, k ≤ r →
        ∃ (M : List W) (hne : M ≠ []),
          M.length = r + 1 + k ∧
          M.head hne = u ∧
          M.getLast hne = v ∧
          M.Nodup ∧
          M.IsChain H.Adj ∧
          (∀ x ∈ M, T.Reachable u x) := by
  classical
  have hex : ∃ n : ℕ, ∃ (L : List W) (hne : L ≠ []),
      L.length = n ∧ L.head hne = u ∧ L.getLast hne = v ∧ L.IsChain T.Adj := by
    obtain ⟨p⟩ := hreach
    obtain ⟨L, hne, hh, hl, hch⟩ := list_chain_of_walk p
    exact ⟨L.length, L, hne, rfl, hh, hl, hch⟩
  let n := Nat.find hex
  obtain ⟨L, hne, hlen, hhead, hlast, hch⟩ := Nat.find_spec hex
  have hmin : ∀ (L' : List W) (hne' : L' ≠ []),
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
      have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1)) (isChain_drop hch (j + 1)) hedge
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
    have hch12 := append_chain_list hL1_ne hL2_ne (isChain_take hch (i + 1)) (isChain_drop hch j) hedge
    have hge := hmin (L1 ++ L2) hne12 hh12 hl12 hch12
    rw [List.length_append, hL1_len, hL2_len] at hge
    omega
  let r := n - 1
  have hr_eq : r + 1 = n := by omega
  have hstep : ∀ i : Fin r, T.Adj (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) :=
    fun i => hch.getElem i.val (by omega)
  have hz_ex : ∀ i : Fin r, ∃ z : W,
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
  refine ⟨r, ?_, ?_, ?_⟩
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
  · intro k hk
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin r))) (n := k) (by simpa using hk)
    let block : Fin r → List W := fun i =>
      if i ∈ S then [L[i.val]'(by omega), z i] else [L[i.val]'(by omega)]
    let prefixM : List W := (List.finRange r).flatMap block
    let M : List W := prefixM ++ [L[r]'(by omega)]
    have hM_ne : M ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hM_len : M.length = r + 1 + k := by
      have hpref : prefixM.length = ∑ i : Fin r, (block i).length := by
        dsimp only [prefixM]
        rw [List.length_flatMap, Fin.sum_univ_def]
      have hsum : ∑ i : Fin r, (block i).length = r + S.card := by
        have hterm : ∀ i : Fin r, (block i).length = 1 + if i ∈ S then 1 else 0 := by
          intro i; dsimp only [block]; split_ifs <;> rfl
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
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
            have hv := congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h)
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
      have hLreach : ∀ w ∈ L, T.Reachable u w := fun w hw => hhead ▸ reachable_of_chain_mem hne hch w hw
      rcases List.mem_append.mp hx with hxp | hxs
      · rcases hM_mem_block x hxp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hLreach _ (List.getElem_mem _)
        · exact (hLreach _ (List.getElem_mem _)).trans (hz1 i).reachable
      · rw [List.mem_singleton] at hxs
        subst hxs
        exact hLreach _ (List.getElem_mem _)
    have haux : ∀ m : ℕ, (hm : m ≤ r) →
        ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m = L[m]'(by omega) ∧
          (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).IsChain H.Adj := by
      intro m hm
      have hgen : ∀ d : ℕ, ∀ m : ℕ, d = r - m → (hm : m ≤ r) →
          ∃ hne_m : ((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)] ≠ [],
            (((List.finRange r).drop m).flatMap block ++ [L[r]'(by omega)]).head hne_m = L[m]'(by omega) ∧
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
          have hdrop_eq : (List.finRange r).drop m = ⟨m, hmlt⟩ :: (List.finRange r).drop (m + 1) := by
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
                  = (block ⟨m, hmlt⟩ ++ tailL).head (List.append_ne_nil_of_left_ne_nil hb_ne _) := by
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
theorem no_U_edge_within_T_component
    {W : Type*} (H T U : SimpleGraph W)
    (hTdef : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hUdef : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H) :
    ∀ u v : W, T.Reachable u v → ¬ U.Adj u v := by
  intro u v hreach hU
  have hHuv : H.Adj u v := (hUdef u v).1 hU |>.1
  have hnoT : ¬ T.Adj u v := fun hT => ((hUdef u v).1 hU).2 ((hTdef u v).1 hT).2
  have huv : u ≠ v := H.ne_of_adj hHuv
  have hTsub : ∀ a b, T.Adj a b → H.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hzb⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hzb.symm⟩, (hTdef z b).2 ⟨hzb, a, haz.symm, hab⟩⟩
  obtain ⟨r, _, hr2, hexp⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hreach
  have hr_ge2 : 2 ≤ r := hr2 hnoT huv
  obtain ⟨m, hm2, hlo, hhi⟩ := exists_pow2_in_interval (r + 1) (by omega)
  obtain ⟨M, hne, hlen, hh, hl, hnd, hch, _⟩ := hexp (2 ^ m - (r + 1)) (by omega)
  have hlen' : M.length = 2 ^ m := by omega
  have hwrap : H.Adj (M.getLast hne) (M.head hne) := by rw [hl, hh]; exact hHuv.symm
  have hge3 : 3 ≤ 2 ^ m := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  exact hnopow2 m hm2 (cycle_copy_of_chain hge3 M hne hlen' hnd hch hwrap)
theorem unique_U_edge_between_T_components
    {W : Type*} (H T U : SimpleGraph W)
    (hTdef : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hUdef : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hnopow2 : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H) :
    ∀ u1 u2 v1 v2 : W,
      ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
  intro u1 u2 v1 v2 hdisj hu12 hv12 hU1 hU2
  by_contra hnot
  have hH1 : H.Adj u1 v1 := ((hUdef u1 v1).1 hU1).1
  have hH2 : H.Adj u2 v2 := ((hUdef u2 v2).1 hU2).1
  have hTsub : ∀ a b, T.Adj a b → H.Adj a b := fun a b h => ((hTdef a b).1 h).1
  have hTtri : ∀ a b, T.Adj a b → ∃ z, T.Adj a z ∧ T.Adj z b := by
    intro a b h
    obtain ⟨hab, z, haz, hzb⟩ := (hTdef a b).1 h
    exact ⟨z, (hTdef a z).2 ⟨haz, b, hab, hzb.symm⟩, (hTdef z b).2 ⟨hzb, a, haz.symm, hab⟩⟩
  obtain ⟨r1, hr1_ne, _, hexp1⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hu12
  obtain ⟨r2, hr2_ne, _, hexp2⟩ := exists_detour_expanded_chain H T hTsub hTtri hc4 hv12.symm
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
  have hch12 : (M1 ++ M2).IsChain H.Adj := by
    refine append_chain_list hne1 hne2 hch1 hch2 ?_
    rw [hl1, hh2]; exact hH2
  have hwrap : H.Adj ((M1 ++ M2).getLast hne12) ((M1 ++ M2).head hne12) := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hl2, hh1]
    exact hH1.symm
  have hge3 : 3 ≤ 2 ^ m := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  exact hnopow2 m hm2 (cycle_copy_of_chain hge3 (M1 ++ M2) hne12 hlen12 hnd12 hch12 hwrap)
end W2CactusQuotient

namespace W2SixRegC6Deficit
open SimpleGraph Finset
theorem forty_five_of_six_regular_girth5_c6_switch
    {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] [Nonempty V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (h6 : ∀ v : V, Q.degree v = 6)
    (htri : ∀ a b c : V, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    (hc4 : ∀ a x b y : V, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y)
    (att : V → V → α)
    (hatt : ∀ v : V, ∀ x : α, ((Q.neighborFinset v).filter (fun b => att v b = x)).card ≤ 2)
    (hc6_ns : ∀ f : Fin 6 → V, Function.Injective f →
      (∀ i : Fin 6, Q.Adj (f i) (f (i + 1))) →
      2 ≤ (Finset.univ.filter (fun i : Fin 6 =>
        att (f i) (f (i + 5)) = att (f i) (f (i + 1)))).card) :
    45 ≤ Fintype.card V := by
  classical
  set m := Fintype.card V with hm_def
  have hm_pos : 0 < m := Fintype.card_pos
  have hL1_card : ∀ v : V, (Q.neighborFinset v).card = 6 := fun v => by
    rw [card_neighborFinset_eq_degree, h6 v]
  let L1 : V → Finset V := fun v => Q.neighborFinset v
  let ch : V → V → Finset V := fun v b => (Q.neighborFinset b).erase v
  have hch_card : ∀ v b : V, b ∈ L1 v → (ch v b).card = 5 := fun v b hb => by
    have hv_in : v ∈ Q.neighborFinset b := (Q.mem_neighborFinset b v).mpr ((Q.mem_neighborFinset v b).mp hb).symm
    rw [card_erase_of_mem hv_in, card_neighborFinset_eq_degree, h6 b]
  have hch_disj : ∀ v b1 b2 : V, b1 ∈ L1 v → b2 ∈ L1 v → b1 ≠ b2 → Disjoint (ch v b1) (ch v b2) := by
    intro v b1 b2 hb1 hb2 hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hvb1 : Q.Adj v b1 := (Q.mem_neighborFinset v b1).mp hb1
    have hvb2 : Q.Adj v b2 := (Q.mem_neighborFinset v b2).mp hb2
    have hb1u : Q.Adj b1 u := (Q.mem_neighborFinset b1 u).mp (mem_of_mem_erase hu1)
    have hb2u : Q.Adj b2 u := (Q.mem_neighborFinset b2 u).mp (mem_of_mem_erase hu2)
    have huv : u ≠ v := (mem_erase.mp hu1).1
    rcases hc4 v b1 u b2 hvb1 hb1u hb2u.symm hvb2.symm with h | h
    · exact huv h.symm
    · exact hne h
  let L2 : V → Finset V := fun v => (L1 v).biUnion (ch v)
  have hL2_card : ∀ v : V, (L2 v).card = 30 := fun v => by
    rw [card_biUnion (fun b1 hb1 b2 hb2 hne => hch_disj v b1 b2 hb1 hb2 hne)]
    rw [sum_congr rfl (fun b hb => hch_card v b hb), sum_const, smul_eq_mul, hL1_card v]
  have hL2_not_v : ∀ v u : V, u ∈ L2 v → u ≠ v := fun v u hu => by
    obtain ⟨b, _, hbu⟩ := mem_biUnion.mp hu
    exact (mem_erase.mp hbu).1
  have hL2_not_L1 : ∀ v u : V, u ∈ L2 v → u ∉ L1 v := fun v u hu hu1 => by
    obtain ⟨b, hb, hbu⟩ := mem_biUnion.mp hu
    exact htri v b u ((Q.mem_neighborFinset v b).mp hb)
      ((Q.mem_neighborFinset b u).mp (mem_of_mem_erase hbu))
      ((Q.mem_neighborFinset v u).mp hu1).symm
  let R : V → Finset V := fun v => Finset.univ \ insert v (L1 v)
  have hL2_sub_R : ∀ v : V, L2 v ⊆ R v := fun v u hu => by
    refine mem_sdiff.mpr ⟨mem_univ u, fun h => ?_⟩
    rcases mem_insert.mp h with huv | h1
    · exact hL2_not_v v u hu huv
    · exact hL2_not_L1 v u hu h1
  have hR_card : ∀ v : V, (R v).card + 7 = m := fun v => by
    have hv_not_L1 : v ∉ L1 v := fun h => Q.loopless.irrefl v ((Q.mem_neighborFinset v v).mp h)
    have hins : (insert v (L1 v)).card = 7 := by rw [card_insert_of_notMem hv_not_L1, hL1_card v]
    have hcard := card_sdiff_add_card_eq_card (subset_univ (insert v (L1 v)))
    rw [card_univ, hins] at hcard
    exact hcard
  have hm_ge37 : 37 ≤ m := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := card_le_card (hL2_sub_R v0)
    rw [hL2_card v0] at h1
    have h2 := hR_card v0
    omega
  have hL2_R_deg : ∀ v u : V, u ∈ L2 v → (Q.neighborFinset u ∩ R v).card = 5 := by
    intro v u hu
    obtain ⟨b0, hb0, hub0⟩ := mem_biUnion.mp hu
    have hvb0 : Q.Adj v b0 := (Q.mem_neighborFinset v b0).mp hb0
    have hb0u : Q.Adj b0 u := (Q.mem_neighborFinset b0 u).mp (mem_of_mem_erase hub0)
    have hEq : Q.neighborFinset u ∩ R v = (Q.neighborFinset u).erase b0 := by
      ext w
      simp only [R, mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, not_or, mem_erase,
        Q.mem_neighborFinset]
      constructor
      · rintro ⟨huw, -, hwL1⟩
        exact ⟨fun h => hwL1 (h ▸ hb0), huw⟩
      · rintro ⟨hwb0, huw⟩
        refine ⟨huw, fun h => hL2_not_L1 v u hu ((Q.mem_neighborFinset v u).mpr (h ▸ huw.symm)), fun hwL1 => ?_⟩
        have hvw : Q.Adj v w := (Q.mem_neighborFinset v w).mp hwL1
        rcases hc4 v b0 u w hvb0 hb0u huw hvw.symm with h | h
        · exact hL2_not_v v u hu h.symm
        · exact hwb0 h.symm
    rw [hEq, card_erase_of_mem ((Q.mem_neighborFinset u b0).mpr hb0u.symm),
      card_neighborFinset_eq_degree, h6 u]
  let B : V → V → Finset V := fun v w => (L1 v).filter (fun b => (Q.neighborFinset w ∩ ch v b).Nonempty)
  have hch_cap_le1 : ∀ v w b : V, b ∈ L1 v → w ∈ R v → (Q.neighborFinset w ∩ ch v b).card ≤ 1 := by
    intro v w b hb hw
    by_contra hgt
    push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := one_lt_card.mp hgt
    have hw1 : Q.Adj w u1 := (Q.mem_neighborFinset w u1).mp (mem_inter.mp hu1).1
    have hw2 : Q.Adj w u2 := (Q.mem_neighborFinset w u2).mp (mem_inter.mp hu2).1
    have hb1 : Q.Adj b u1 := (Q.mem_neighborFinset b u1).mp (mem_of_mem_erase (mem_inter.mp hu1).2)
    have hb2 : Q.Adj b u2 := (Q.mem_neighborFinset b u2).mp (mem_of_mem_erase (mem_inter.mp hu2).2)
    have hwb : w ≠ b := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hb))
    rcases hc4 w u1 b u2 hw1 hb1.symm hb2 hw2.symm with h | h
    · exact hwb h
    · exact hne h
  have hB_card_eq : ∀ v w : V, w ∈ R v → (B v w).card = (Q.neighborFinset w ∩ L2 v).card := by
    intro v w hw
    have hun : Q.neighborFinset w ∩ L2 v = (B v w).biUnion (fun b => Q.neighborFinset w ∩ ch v b) := by
      ext u
      simp only [L2, B, mem_inter, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨huw, b, hb, hub⟩
        exact ⟨b, ⟨hb, ⟨u, mem_inter.mpr ⟨huw, hub⟩⟩⟩, huw, hub⟩
      · rintro ⟨b, ⟨hb, _⟩, huw, hub⟩
        exact ⟨huw, b, hb, hub⟩
    rw [hun, card_biUnion]
    · have h1 : ∀ b ∈ B v w, (Q.neighborFinset w ∩ ch v b).card = 1 := fun b hb => by
        have hpos := card_pos.mpr (mem_filter.mp hb).2
        have hle := hch_cap_le1 v w b (mem_filter.mp hb).1 hw
        omega
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
    · intro b1 hb1 b2 hb2 hne
      exact Disjoint.mono inter_subset_right inter_subset_right
        (hch_disj v b1 b2 (mem_filter.mp hb1).1 (mem_filter.mp hb2).1 hne)
  have hsum_B : ∀ v : V, ∑ w ∈ R v, (B v w).card = 150 := by
    intro v
    rw [sum_congr rfl (fun w hw => hB_card_eq v w hw)]
    have hd : ∑ w ∈ R v, (Q.neighborFinset w ∩ L2 v).card = ∑ u ∈ L2 v, (Q.neighborFinset u ∩ R v).card := by
      have hA : ∀ w ∈ R v, (Q.neighborFinset w ∩ L2 v).card = ∑ u ∈ L2 v, if Q.Adj w u then 1 else 0 := fun w _ => by
        rw [← card_filter]; congr 1; ext u; simp [Q.mem_neighborFinset, and_comm]
      have hB : ∀ u ∈ L2 v, (Q.neighborFinset u ∩ R v).card = ∑ w ∈ R v, if Q.Adj w u then 1 else 0 := fun u _ => by
        rw [← card_filter]; congr 1; ext w; simp [Q.mem_neighborFinset, Q.adj_comm, and_comm]
      rw [sum_congr rfl hA, sum_congr rfl hB, sum_comm]
    rw [hd, sum_congr rfl (fun u hu => hL2_R_deg v u hu), sum_const, smul_eq_mul, hL2_card v]
  let C6 : Finset (Fin 6 → V) := Finset.univ.filter (fun f : Fin 6 → V =>
    Function.Injective f ∧ ∀ i : Fin 6, Q.Adj (f i) (f (i + 1)))
  let NS : Fin 6 → Finset (Fin 6 → V) := fun i =>
    C6.filter (fun f => att (f i) (f (i + 5)) = att (f i) (f (i + 1)))
  have hNS_eq : ∀ i : Fin 6, (NS i).card = (NS 0).card := by
    intro i
    refine Finset.card_bij (fun f _ => fun j : Fin 6 => f (j + i)) ?_ ?_ ?_
    · intro f hf
      have hfC := (mem_filter.mp hf).1
      have hns := (mem_filter.mp hf).2
      have ⟨hinj, hadj⟩ := (mem_filter.mp hfC).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · intro a b hab
        have h1 := hinj hab
        have hfin : ∀ x y z : Fin 6, x + z = y + z → x = y := by decide
        exact hfin a b i h1
      · intro j
        dsimp only
        have e : j + 1 + i = j + i + 1 := (by decide : ∀ a b : Fin 6, a + 1 + b = a + b + 1) j i
        rw [e]; exact hadj (j + i)
      · dsimp only
        have e0 : (0 : Fin 6) + i = i := (by decide : ∀ a : Fin 6, 0 + a = a) i
        have e5 : (0 : Fin 6) + 5 + i = i + 5 := (by decide : ∀ a : Fin 6, 0 + 5 + a = a + 5) i
        have e1 : (0 : Fin 6) + 1 + i = i + 1 := (by decide : ∀ a : Fin 6, 0 + 1 + a = a + 1) i
        rw [e0, e5, e1]; exact hns
    · intro f1 _ f2 _ heq
      funext j
      have h := congrFun heq (j - i)
      have e : j - i + i = j := (by decide : ∀ a b : Fin 6, a - b + b = a) j i
      simpa [e] using h
    · intro g hg
      have hgC := (mem_filter.mp hg).1
      have hns := (mem_filter.mp hg).2
      have ⟨hinj, hadj⟩ := (mem_filter.mp hgC).2
      refine ⟨fun j => g (j - i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro a b hab
        have h1 := hinj hab
        have hfin : ∀ x y z : Fin 6, x - z = y - z → x = y := by decide
        exact hfin a b i h1
      · intro j
        dsimp only
        have e : j + 1 - i = (j - i) + 1 := (by decide : ∀ a b : Fin 6, a + 1 - b = a - b + 1) j i
        rw [e]; exact hadj (j - i)
      · dsimp only
        have e0 : i - i = 0 := (by decide : ∀ a : Fin 6, a - a = 0) i
        have e5 : i + 5 - i = (0 : Fin 6) + 5 := (by decide : ∀ a : Fin 6, a + 5 - a = 0 + 5) i
        have e1 : i + 1 - i = (0 : Fin 6) + 1 := (by decide : ∀ a : Fin 6, a + 1 - a = 0 + 1) i
        rw [e0, e5, e1]; exact hns
      · funext j
        dsimp only
        have e : j + i - i = j := (by decide : ∀ a b : Fin 6, a + b - b = a) j i
        simp [e]
  have hC6_le_3NS0 : C6.card ≤ 3 * (NS 0).card := by
    have h1 : 2 * C6.card ≤ ∑ f ∈ C6, (Finset.univ.filter (fun i : Fin 6 =>
        att (f i) (f (i + 5)) = att (f i) (f (i + 1)))).card := by
      calc 2 * C6.card = ∑ _f ∈ C6, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun f hf =>
            hc6_ns f (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2
    have h2 : ∑ f ∈ C6, (Finset.univ.filter (fun i : Fin 6 =>
        att (f i) (f (i + 5)) = att (f i) (f (i + 1)))).card = ∑ i : Fin 6, (NS i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp [NS]
    rw [h2, sum_congr rfl (fun i _ => hNS_eq i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  let C6_v : V → Finset (Fin 6 → V) := fun v0 => C6.filter (fun f => f 0 = v0)
  let NS0_v : V → Finset (Fin 6 → V) := fun v0 => (NS 0).filter (fun f => f 0 = v0)
  have hC6_sum_v : C6.card = ∑ v0 : V, (C6_v v0).card := by
    have hun : C6 = Finset.univ.biUnion C6_v := by
      ext f; simp [C6_v]
    conv_lhs => rw [hun]
    refine card_biUnion fun v1 _ v2 _ hne => ?_
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact hne ((mem_filter.mp hf1).2.symm.trans (mem_filter.mp hf2).2)
  have hNS0_sum_v : (NS 0).card = ∑ v0 : V, (NS0_v v0).card := by
    have hun : NS 0 = Finset.univ.biUnion NS0_v := by
      ext f; simp [NS0_v]
    conv_lhs => rw [hun]
    refine card_biUnion fun v1 _ v2 _ hne => ?_
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact hne ((mem_filter.mp hf1).2.symm.trans (mem_filter.mp hf2).2)
  have hlocal : ∀ v0 : V,
      (C6_v v0).card = ∑ w ∈ R v0, (B v0 w).card * ((B v0 w).card - 1) ∧
      (NS0_v v0).card ≤ 150 := by
    intro v0
    let T_all : Finset (Σ w : V, V × V) := (R v0).sigma (fun w => (B v0 w).offDiag)
    let T_ns : Finset (Σ w : V, V × V) :=
      (R v0).sigma (fun w => (B v0 w).offDiag.filter (fun p => att v0 p.2 = att v0 p.1))
    have hmap_mem : ∀ f ∈ C6_v v0, (⟨f 3, (f 1, f 5)⟩ : Σ _ : V, V × V) ∈ T_all := by
      intro f hf
      have hfC := (mem_filter.mp hf).1
      have hf0 : f 0 = v0 := (mem_filter.mp hf).2
      have ⟨hinj, hadj⟩ := (mem_filter.mp hfC).2
      have e01 : Q.Adj v0 (f 1) := hf0 ▸ hadj 0
      have e12 : Q.Adj (f 1) (f 2) := hadj 1
      have e23 : Q.Adj (f 2) (f 3) := hadj 2
      have e34 : Q.Adj (f 3) (f 4) := hadj 3
      have e45 : Q.Adj (f 4) (f 5) := hadj 4
      have e50 : Q.Adj (f 5) v0 := hf0 ▸ (show Q.Adj (f 5) (f (5 + 1)) from hadj 5)
      have hf1L1 : f 1 ∈ L1 v0 := (Q.mem_neighborFinset v0 (f 1)).mpr e01
      have hf5L1 : f 5 ∈ L1 v0 := (Q.mem_neighborFinset v0 (f 5)).mpr e50.symm
      have hf3R : f 3 ∈ R v0 := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
        rcases mem_insert.mp h with h0 | h1
        · exact absurd (hinj (h0.trans hf0.symm)) (by decide)
        · have hv3 : Q.Adj v0 (f 3) := (Q.mem_neighborFinset v0 (f 3)).mp h1
          rcases hc4 v0 (f 1) (f 2) (f 3) e01 e12 e23 hv3.symm with hEq | hEq
          · exact absurd (hinj (hf0.trans hEq)) (by decide)
          · exact absurd (hinj hEq) (by decide)
      have hf2ch : f 2 ∈ ch v0 (f 1) := mem_erase.mpr
        ⟨fun h => absurd (hinj (h.trans hf0.symm)) (by decide), (Q.mem_neighborFinset (f 1) (f 2)).mpr e12⟩
      have hf4ch : f 4 ∈ ch v0 (f 5) := mem_erase.mpr
        ⟨fun h => absurd (hinj (h.trans hf0.symm)) (by decide), (Q.mem_neighborFinset (f 5) (f 4)).mpr e45.symm⟩
      have hf1B : f 1 ∈ B v0 (f 3) := mem_filter.mpr ⟨hf1L1, ⟨f 2, mem_inter.mpr ⟨(Q.mem_neighborFinset _ _).mpr e23.symm, hf2ch⟩⟩⟩
      have hf5B : f 5 ∈ B v0 (f 3) := mem_filter.mpr ⟨hf5L1, ⟨f 4, mem_inter.mpr ⟨(Q.mem_neighborFinset _ _).mpr e34, hf4ch⟩⟩⟩
      refine mem_sigma.mpr ⟨hf3R, mem_offDiag.mpr ⟨hf1B, hf5B, fun h => absurd (hinj h) (by decide)⟩⟩
    have hmap_inj : ∀ f1 ∈ C6_v v0, ∀ f2 ∈ C6_v v0,
        (⟨f1 3, (f1 1, f1 5)⟩ : Σ _ : V, V × V) = ⟨f2 3, (f2 1, f2 5)⟩ → f1 = f2 := by
      intro f1 hf1 f2 hf2 heq
      have h3 : f1 3 = f2 3 := congrArg Sigma.fst heq
      have h15 : (f1 1, f1 5) = (f2 1, f2 5) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have h1 : f1 1 = f2 1 := congrArg Prod.fst h15
      have h5 : f1 5 = f2 5 := congrArg Prod.snd h15
      have h0 : f1 0 = f2 0 := (mem_filter.mp hf1).2.trans (mem_filter.mp hf2).2.symm
      have hf1_0 := (mem_filter.mp hf1).2
      have ⟨hinj1, hadj1⟩ := (mem_filter.mp (mem_filter.mp hf1).1).2
      have ⟨_, hadj2⟩ := (mem_filter.mp (mem_filter.mp hf2).1).2
      have h2 : f1 2 = f2 2 := by
        have e1 : Q.Adj (f1 1) (f1 2) := hadj1 1
        have e2 : Q.Adj (f1 2) (f1 3) := hadj1 2
        have e3 : Q.Adj (f1 3) (f2 2) := h3 ▸ (hadj2 2).symm
        have e4 : Q.Adj (f2 2) (f1 1) := h1 ▸ (hadj2 1).symm
        rcases hc4 (f1 1) (f1 2) (f1 3) (f2 2) e1 e2 e3 e4 with h | h
        · exact absurd (hinj1 h) (by decide)
        · exact h
      have h4 : f1 4 = f2 4 := by
        have e1 : Q.Adj (f1 3) (f1 4) := hadj1 3
        have e2 : Q.Adj (f1 4) (f1 5) := hadj1 4
        have e3 : Q.Adj (f1 5) (f2 4) := h5 ▸ (hadj2 4).symm
        have e4 : Q.Adj (f2 4) (f1 3) := h3 ▸ (hadj2 3).symm
        rcases hc4 (f1 3) (f1 4) (f1 5) (f2 4) e1 e2 e3 e4 with h | h
        · exact absurd (hinj1 h) (by decide)
        · exact h
      funext i
      fin_cases i <;> assumption
    have hmap_surj : ∀ t ∈ T_all, ∃ f ∈ C6_v v0, (⟨f 3, (f 1, f 5)⟩ : Σ _ : V, V × V) = t := by
      rintro ⟨w, b1, b2⟩ ht
      have ⟨hwR, hp⟩ := mem_sigma.mp ht
      have ⟨hb1B, hb2B, hb12⟩ := mem_offDiag.mp hp
      have hb1L1 := (mem_filter.mp hb1B).1
      have hb2L1 := (mem_filter.mp hb2B).1
      obtain ⟨u1, hu1⟩ := (mem_filter.mp hb1B).2
      obtain ⟨u2, hu2⟩ := (mem_filter.mp hb2B).2
      have hwu1 : Q.Adj w u1 := (Q.mem_neighborFinset w u1).mp (mem_inter.mp hu1).1
      have hwu2 : Q.Adj w u2 := (Q.mem_neighborFinset w u2).mp (mem_inter.mp hu2).1
      have hu1ch := (mem_inter.mp hu1).2
      have hu2ch := (mem_inter.mp hu2).2
      have hb1u1 : Q.Adj b1 u1 := (Q.mem_neighborFinset b1 u1).mp (mem_of_mem_erase hu1ch)
      have hb2u2 : Q.Adj b2 u2 := (Q.mem_neighborFinset b2 u2).mp (mem_of_mem_erase hu2ch)
      have hv0b1 : Q.Adj v0 b1 := (Q.mem_neighborFinset v0 b1).mp hb1L1
      have hv0b2 : Q.Adj v0 b2 := (Q.mem_neighborFinset v0 b2).mp hb2L1
      have hu1L2 : u1 ∈ L2 v0 := mem_biUnion.mpr ⟨b1, hb1L1, hu1ch⟩
      have hu2L2 : u2 ∈ L2 v0 := mem_biUnion.mpr ⟨b2, hb2L1, hu2ch⟩
      have hu12 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp (hch_disj v0 b1 b2 hb1L1 hb2L1 hb12) hu1ch (h ▸ hu2ch)
      have hw_not_v0 : w ≠ v0 := fun h => (mem_sdiff.mp hwR).2 (mem_insert.mpr (Or.inl h))
      have hw_not_L1 : w ∉ L1 v0 := fun h => (mem_sdiff.mp hwR).2 (mem_insert.mpr (Or.inr h))
      let f : Fin 6 → V := fun i =>
        if i = 0 then v0 else if i = 1 then b1 else if i = 2 then u1
        else if i = 3 then w else if i = 4 then u2 else b2
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hv0b1_ne : v0 ≠ b1 := hv0b1.ne
        have hv0u1_ne : v0 ≠ u1 := (hL2_not_v v0 u1 hu1L2).symm
        have hv0w_ne : v0 ≠ w := hw_not_v0.symm
        have hv0u2_ne : v0 ≠ u2 := (hL2_not_v v0 u2 hu2L2).symm
        have hv0b2_ne : v0 ≠ b2 := hv0b2.ne
        have hb1u1_ne : b1 ≠ u1 := hb1u1.ne
        have hb1w_ne : b1 ≠ w := fun h => hw_not_L1 (h ▸ hb1L1)
        have hb1u2_ne : b1 ≠ u2 := fun h => hL2_not_L1 v0 u2 hu2L2 (h ▸ hb1L1)
        have hu1w_ne : u1 ≠ w := hwu1.ne.symm
        have hu1b2_ne : u1 ≠ b2 := fun h => hL2_not_L1 v0 u1 hu1L2 (h ▸ hb2L1)
        have hwu2_ne : w ≠ u2 := hwu2.ne
        have hwb2_ne : w ≠ b2 := fun h => hw_not_L1 (h ▸ hb2L1)
        have hu2b2_ne : u2 ≠ b2 := hb2u2.ne.symm
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
          first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
      have hf_adj : ∀ i : Fin 6, Q.Adj (f i) (f (i + 1)) := by
        intro i
        fin_cases i <;> simp [f, hv0b1, hb1u1, hwu1.symm, hwu2, hb2u2.symm, hv0b2.symm]
      refine ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ f, hf_inj, hf_adj⟩, rfl⟩, rfl⟩
    have hC6_v_eq : (C6_v v0).card = T_all.card :=
      Finset.card_bij (fun f _ => (⟨f 3, (f 1, f 5)⟩ : Σ _ : V, V × V)) hmap_mem hmap_inj
        (fun t ht => let ⟨f, hf, hEq⟩ := hmap_surj t ht; ⟨f, hf, hEq⟩)
    have hT_all_card : T_all.card = ∑ w ∈ R v0, (B v0 w).card * ((B v0 w).card - 1) := by
      simp only [T_all, card_sigma, offDiag_card]
      refine sum_congr rfl fun w _ => ?_
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hNS0_v_le : (NS0_v v0).card ≤ T_ns.card := by
      refine Finset.card_le_card_of_injOn (fun f => (⟨f 3, (f 1, f 5)⟩ : Σ _ : V, V × V)) ?_ ?_
      · intro f hf
        simp only [mem_coe] at hf ⊢
        have hf_ns := (mem_filter.mp hf).1
        have hf0 := (mem_filter.mp hf).2
        have hfC := (mem_filter.mp hf_ns).1
        have hatt_eq : att (f 0) (f (0 + 5)) = att (f 0) (f (0 + 1)) := (mem_filter.mp hf_ns).2
        have hmem := hmap_mem f (mem_filter.mpr ⟨hfC, hf0⟩)
        have ⟨hwR, hp⟩ := mem_sigma.mp hmem
        refine mem_sigma.mpr ⟨hwR, mem_filter.mpr ⟨hp, ?_⟩⟩
        simpa [hf0] using hatt_eq
      · intro f1 hf1 f2 hf2 heq
        simp only [mem_coe] at hf1 hf2
        exact hmap_inj f1 (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf1).1).1, (mem_filter.mp hf1).2⟩)
          f2 (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf2).1).1, (mem_filter.mp hf2).2⟩) heq
    have hT_ns_le : T_ns.card ≤ 150 := by
      have hper_w : ∀ w ∈ R v0, ((B v0 w).offDiag.filter (fun p => att v0 p.2 = att v0 p.1)).card ≤ (B v0 w).card := by
        intro w _
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp; simp only [mem_coe] at hp ⊢; exact (mem_offDiag.mp (mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 hfst
          simp only [mem_coe] at hp1 hp2
          have h1 := mem_offDiag.mp (mem_filter.mp hp1).1
          have h2 := mem_offDiag.mp (mem_filter.mp hp2).1
          have ha1 : att v0 p1.2 = att v0 p1.1 := (mem_filter.mp hp1).2
          have ha2 : att v0 p2.2 = att v0 p2.1 := (mem_filter.mp hp2).2
          have hfst' : p1.1 = p2.1 := hfst
          have hsub : ({p1.1, p1.2, p2.2} : Finset V) ⊆ (Q.neighborFinset v0).filter (fun b => att v0 b = att v0 p1.1) := by
            intro b hb
            simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨(mem_filter.mp h1.1).1, rfl⟩
            · exact mem_filter.mpr ⟨(mem_filter.mp h1.2.1).1, ha1⟩
            · exact mem_filter.mpr ⟨(mem_filter.mp h2.2.1).1, ha2.trans (hfst'.symm ▸ rfl)⟩
          have hle2 := (card_le_card hsub).trans (hatt v0 (att v0 p1.1))
          have hsnd : p1.2 = p2.2 := by
            by_contra hne
            have hne1 : p1.1 ≠ p1.2 := h1.2.2
            have hne2 : p1.1 ≠ p2.2 := hfst'.symm ▸ h2.2.2
            have h3 : ({p1.1, p1.2, p2.2} : Finset V).card = 3 := by
              rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne]
            omega
          exact Prod.ext hfst' hsnd
      calc T_ns.card = ∑ w ∈ R v0, ((B v0 w).offDiag.filter (fun p => att v0 p.2 = att v0 p.1)).card := card_sigma _ _
        _ ≤ ∑ w ∈ R v0, (B v0 w).card := sum_le_sum hper_w
        _ = 150 := hsum_B v0
    exact ⟨hC6_v_eq.trans hT_all_card, hNS0_v_le.trans hT_ns_le⟩
  have hQuad_v : ∀ v0 : V, 1050 ≤ (C6_v v0).card + 16 * (m - 7) := by
    intro v0
    have hpt : ∀ w ∈ R v0, 7 * (B v0 w).card ≤ (B v0 w).card * ((B v0 w).card - 1) + 16 := by
      intro w _
      set k := (B v0 w).card
      by_cases hk : k ≤ 7
      · interval_cases k <;> decide
      · have h1 : 7 * k ≤ k * (k - 1) := by
          have : 7 ≤ k - 1 := by omega
          calc 7 * k = k * 7 := mul_comm _ _
            _ ≤ k * (k - 1) := Nat.mul_le_mul_left k this
        omega
    have hsum_ineq : ∑ w ∈ R v0, 7 * (B v0 w).card ≤
        ∑ w ∈ R v0, ((B v0 w).card * ((B v0 w).card - 1) + 16) := sum_le_sum hpt
    rw [← mul_sum, hsum_B v0, sum_add_distrib, ← (hlocal v0).1, sum_const, smul_eq_mul] at hsum_ineq
    have hR_eq : (R v0).card = m - 7 := by have := hR_card v0; omega
    rw [hR_eq, mul_comm (m - 7) 16] at hsum_ineq
    exact hsum_ineq
  have hNS0_le : (NS 0).card ≤ 150 * m := by
    rw [hNS0_sum_v]
    calc ∑ v0 : V, (NS0_v v0).card ≤ ∑ _v0 : V, 150 := sum_le_sum (fun v0 _ => (hlocal v0).2)
      _ = 150 * m := by rw [sum_const, card_univ, smul_eq_mul, mul_comm, hm_def]
  have hC6_le : C6.card ≤ 450 * m := by
    calc C6.card ≤ 3 * (NS 0).card := hC6_le_3NS0
      _ ≤ 3 * (150 * m) := Nat.mul_le_mul_left 3 hNS0_le
      _ = 450 * m := by ring
  have hsum_Q : 1050 * m ≤ C6.card + 16 * (m - 7) * m := by
    calc 1050 * m = ∑ _v0 : V, 1050 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm, hm_def]
      _ ≤ ∑ v0 : V, ((C6_v v0).card + 16 * (m - 7)) := sum_le_sum (fun v0 _ => hQuad_v v0)
      _ = C6.card + 16 * (m - 7) * m := by
          rw [sum_add_distrib, ← hC6_sum_v, sum_const, card_univ, smul_eq_mul, mul_comm, hm_def]
  have hfinal : 600 * m ≤ (16 * (m - 7)) * m := by
    have h1 : 1050 * m ≤ 450 * m + 16 * (m - 7) * m := hsum_Q.trans (Nat.add_le_add_right hC6_le _)
    omega
  have hfinal' : 600 ≤ 16 * (m - 7) := Nat.le_of_mul_le_mul_right hfinal hm_pos
  omega
end W2SixRegC6Deficit

namespace W2QuarticC5CycleLift
open SimpleGraph Finset
private theorem cycle_copy_of_fin_adj
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → W) (hf_inj : Function.Injective f)
    (hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    SimpleGraph.cycleGraph n ⊑ H := by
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
private theorem cycle_copy_of_chain
    {W : Type*} {H : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n)
    (L : List W) (hne : L ≠ []) (hlen : L.length = n) (hnd : L.Nodup)
    (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast hne) (L.head hne)) :
    SimpleGraph.cycleGraph n ⊑ H := by
  let f : Fin n → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congrArg Fin.val
      (hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hf_step : ∀ i : Fin n,
      H.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      exact hchain.getElem i.val (by omega)
    · have hilast : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by
        rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f i = L.getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [f]
        congr 1
        omega
      have h2 : f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = L.head hne := by
        rw [List.head_eq_getElem_zero]
        simp only [f, hmod]
      rw [h1, h2]
      exact hwrap
  exact cycle_copy_of_fin_adj hn f hf_inj hf_step
private theorem no_cycleGraph4_of_hc4
    {W : Type*} {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) :
    ¬ SimpleGraph.cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  rcases hc4 _ _ _ _ e01 e12 e23 e30 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)
private theorem uniq_tri_of_degT_eq_two
    {W : Type*} [Fintype W] [DecidableEq W]
    {H T : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hdeg : ∀ v : W, T.degree v = 2) (v : W) :
    ∃ a b : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧
      ∀ c d : W, H.Adj v c → H.Adj v d → H.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hcard : (T.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab_ne, hNeq⟩ := Finset.card_eq_two.mp hcard
  have haT : T.Adj v a := (T.mem_neighborFinset v a).1 (by rw [hNeq]; simp)
  have hbT : T.Adj v b := (T.mem_neighborFinset v b).1 (by rw [hNeq]; simp)
  obtain ⟨hva, w, hvw, hwa⟩ := (hT v a).1 haT
  obtain ⟨hvb, _⟩ := (hT v b).1 hbT
  have hwT : w ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v w).2 ((hT v w).2 ⟨hvw, a, hva, hwa.symm⟩)
  rw [hNeq, mem_insert, mem_singleton] at hwT
  have hwb : w = b := by
    rcases hwT with rfl | rfl
    · exact (H.loopless.irrefl _ hwa).elim
    · rfl
  have hab : H.Adj a b := hwb ▸ hwa.symm
  refine ⟨a, b, hva, hvb, hab, fun c d hvc hvd hcd => ?_⟩
  have hcT : c ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v c).2 ((hT v c).2 ⟨hvc, d, hvd, hcd.symm⟩)
  have hdT : d ∈ T.neighborFinset v :=
    (T.mem_neighborFinset v d).2 ((hT v d).2 ⟨hvd, c, hvc, hcd⟩)
  rw [hNeq, mem_insert, mem_singleton] at hcT hdT
  have hcd_ne : c ≠ d := H.ne_of_adj hcd
  rcases hcT with rfl | rfl <;> rcases hdT with rfl | rfl
  · exact (hcd_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd_ne rfl).elim
theorem cycle_lift_interval
    {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {r : ℕ} (hr : 3 ≤ r)
    (a b c : Fin r → W)
    (hab : ∀ i : Fin r, H.Adj (a i) (b i))
    (hbc : ∀ i : Fin r, H.Adj (b i) (c i))
    (hca : ∀ i : Fin r, H.Adj (c i) (a i))
    (hdisj : ∀ i j : Fin r, i ≠ j →
      ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅)
    (x y : Fin r → W)
    (hx : ∀ i : Fin r, x i ∈ ({a i, b i, c i} : Finset W))
    (hy : ∀ i : Fin r, y i ∈ ({a i, b i, c i} : Finset W))
    (hnext : ∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (L : ℕ)
    (hL_lo : r + (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card ≤ L)
    (hL_hi : L ≤ r + 2 * (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card) :
    SimpleGraph.cycleGraph L ⊑ H := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => x i ≠ y i)
  change r + S.card ≤ L at hL_lo
  change L ≤ r + 2 * S.card at hL_hi
  have hdiff_le : L - (r + S.card) ≤ S.card := by omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hdiff_le
  have hxy_adj : ∀ i : Fin r, x i ≠ y i → H.Adj (x i) (y i) := by
    intro i hne
    have hxi := hx i
    have hyi := hy i
    simp only [mem_insert, mem_singleton] at hxi hyi
    rcases hxi with hx1 | hx2 | hx3 <;> rcases hyi with hy1 | hy2 | hy3
    · exact (hne (hx1.trans hy1.symm)).elim
    · exact hx1.symm ▸ hy2.symm ▸ hab i
    · exact hx1.symm ▸ hy3.symm ▸ (hca i).symm
    · exact hx2.symm ▸ hy1.symm ▸ (hab i).symm
    · exact (hne (hx2.trans hy2.symm)).elim
    · exact hx2.symm ▸ hy3.symm ▸ hbc i
    · exact hx3.symm ▸ hy1.symm ▸ hca i
    · exact hx3.symm ▸ hy2.symm ▸ (hbc i).symm
    · exact (hne (hx3.trans hy3.symm)).elim
  have hex_z : ∀ i : Fin r, ∃ w : W, x i ≠ y i →
      w ∈ ({a i, b i, c i} : Finset W) ∧ w ≠ x i ∧ w ≠ y i ∧ H.Adj (x i) w ∧ H.Adj w (y i) := by
    intro i
    by_cases hne : x i = y i
    · exact ⟨a i, fun h => (h hne).elim⟩
    · have hxi := hx i
      have hyi := hy i
      simp only [mem_insert, mem_singleton] at hxi hyi
      rcases hxi with hx1 | hx2 | hx3 <;> rcases hyi with hy1 | hy2 | hy3
      · exact (hne (hx1.trans hy1.symm)).elim
      · refine ⟨c i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx1]; exact H.ne_of_adj (hca i)
        · rw [hy2]; exact (H.ne_of_adj (hbc i)).symm
        · rw [hx1]; exact (hca i).symm
        · rw [hy2]; exact (hbc i).symm
      · refine ⟨b i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx1]; exact (H.ne_of_adj (hab i)).symm
        · rw [hy3]; exact H.ne_of_adj (hbc i)
        · rw [hx1]; exact hab i
        · rw [hy3]; exact hbc i
      · refine ⟨c i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx2]; exact (H.ne_of_adj (hbc i)).symm
        · rw [hy1]; exact H.ne_of_adj (hca i)
        · rw [hx2]; exact hbc i
        · rw [hy1]; exact hca i
      · exact (hne (hx2.trans hy2.symm)).elim
      · refine ⟨a i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx2]; exact H.ne_of_adj (hab i)
        · rw [hy3]; exact (H.ne_of_adj (hca i)).symm
        · rw [hx2]; exact (hab i).symm
        · rw [hy3]; exact (hca i).symm
      · refine ⟨b i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx3]; exact H.ne_of_adj (hbc i)
        · rw [hy1]; exact (H.ne_of_adj (hab i)).symm
        · rw [hx3]; exact (hbc i).symm
        · rw [hy1]; exact (hab i).symm
      · refine ⟨a i, fun _ => ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
        · rw [hx3]; exact (H.ne_of_adj (hca i)).symm
        · rw [hy2]; exact H.ne_of_adj (hab i)
        · rw [hx3]; exact hca i
        · rw [hy2]; exact hab i
      · exact (hne (hx3.trans hy3.symm)).elim
  choose z hz using hex_z
  let seg : Fin r → List W := fun i =>
    if x i = y i then [x i]
    else if i ∈ S' then [x i, z i, y i]
    else [x i, y i]
  have hseg_ne : ∀ i : Fin r, seg i ≠ [] := by
    intro i; dsimp only [seg]; split_ifs <;> simp
  have hseg_head : ∀ i : Fin r, (seg i).head (hseg_ne i) = x i := by
    intro i; dsimp only [seg]; split_ifs <;> rfl
  have hseg_last : ∀ i : Fin r, (seg i).getLast (hseg_ne i) = y i := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · simpa using h1
    · rfl
    · rfl
  have hseg_nd : ∀ i : Fin r, (seg i).Nodup := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · exact List.nodup_singleton (x i)
    · obtain ⟨_, hzx, hzy, _, _⟩ := hz i h1
      simp [hzx.symm, h1, hzy]
    · simp [h1]
  have hseg_chain : ∀ i : Fin r, (seg i).IsChain H.Adj := by
    intro i
    dsimp only [seg]
    split_ifs with h1 h2
    · exact List.isChain_singleton (x i)
    · obtain ⟨_, _, _, hxz, hzy⟩ := hz i h1
      exact List.IsChain.cons_cons hxz (List.IsChain.cons_cons hzy (List.isChain_singleton (y i)))
    · exact List.IsChain.cons_cons (hxy_adj i h1) (List.isChain_singleton (y i))
  have hseg_mem : ∀ i : Fin r, ∀ w ∈ seg i, w ∈ ({a i, b i, c i} : Finset W) := by
    intro i w hw
    dsimp only [seg] at hw
    split_ifs at hw with h1 h2
    · simp only [List.mem_singleton] at hw
      exact hw ▸ hx i
    · obtain ⟨hzm, _, _, _, _⟩ := hz i h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx i
      · exact hzm
      · exact hy i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hx i
      · exact hy i
  have hseg_len : ∀ i : Fin r,
      (seg i).length = 1 + (if i ∈ S then 1 else 0) + (if i ∈ S' then 1 else 0) := by
    intro i
    dsimp only [seg]
    by_cases h1 : x i = y i
    · have hiS : i ∉ S := by simp [S, h1]
      have hiS' : i ∉ S' := fun h => hiS (hS'_sub h)
      simp [h1, hiS, hiS']
    · have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, h1⟩
      by_cases h2 : i ∈ S'
      · simp [h1, h2, hiS]
      · simp [h1, h2, hiS]
  let Llist : List W := (List.finRange r).flatMap seg
  have hLlist_len : Llist.length = L := by
    have hflat : Llist.length = ((List.finRange r).map (fun i => (seg i).length)).sum := by
      simp [Llist, List.length_flatMap]
    rw [hflat, ← Fin.sum_univ_def]
    have hsum : ∑ i : Fin r, (seg i).length =
        ∑ i : Fin r, (1 + (if i ∈ S then 1 else 0) + (if i ∈ S' then 1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => hseg_len i)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_boole, Finset.sum_boole]
    have hfiltS : (Finset.univ.filter fun i : Fin r => i ∈ S) = S := by
      ext i; simp
    have hfiltS' : (Finset.univ.filter fun i : Fin r => i ∈ S') = S' := by
      ext i; simp
    rw [hfiltS, hfiltS']
    simp only [Nat.cast_id]
    omega
  have hLlist_nd : Llist.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hseg_nd i, ?_⟩
    apply List.Pairwise.imp_of_mem _ (List.nodup_finRange r)
    intro i j _ _ hij w hwi hwj
    have hmem : w ∈ ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} :=
      mem_inter.mpr ⟨hseg_mem i w hwi, hseg_mem j w hwj⟩
    rw [hdisj i j hij] at hmem
    exact Finset.notMem_empty w hmem
  have hpref : ∀ n : ℕ, (hn : n ≤ r) → (hpos : 0 < n) →
      let P := ((List.finRange r).take n).flatMap seg
      ∃ hne : P ≠ [], P.head hne = x ⟨0, by omega⟩ ∧
        P.IsChain H.Adj ∧ P.getLast hne = y ⟨n - 1, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have htake : (List.finRange r).take 1 = [⟨0, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only
        rw [htake, List.flatMap_singleton]
        exact ⟨hseg_ne _, hseg_head _, hseg_chain _, hseg_last _⟩
      · obtain ⟨hne_m, hhead_m, hchain_m, hlast_m⟩ := ih (by omega) (by omega)
        have htake : (List.finRange r).take (m + 1) =
            (List.finRange r).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        dsimp only
        rw [htake, List.flatMap_append, List.flatMap_singleton]
        set Pm := ((List.finRange r).take m).flatMap seg
        set sm := seg ⟨m, by omega⟩
        have hne_app : Pm ++ sm ≠ [] := List.append_ne_nil_of_left_ne_nil hne_m _
        refine ⟨hne_app, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne_m]
          exact hhead_m
        · rw [List.isChain_append]
          refine ⟨hchain_m, hseg_chain _, ?_⟩
          intro u hu v hv
          have hu_eq : u = Pm.getLast hne_m := by
            rw [List.getLast?_eq_some_getLast hne_m] at hu
            exact Option.some.inj hu.symm
          have hv_eq : v = sm.head (hseg_ne _) := by
            rw [List.head?_eq_some_head (hseg_ne _)] at hv
            exact Option.some.inj hv.symm
          rw [hu_eq, hv_eq, hlast_m, hseg_head]
          have hstep := hnext ⟨m - 1, by omega⟩
          have hmod : (m - 1 + 1) % r = m := by
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
          simpa [hmod] using hstep
        · rw [List.getLast_append_of_ne_nil _ (hseg_ne _)]
          simpa using hseg_last ⟨m, by omega⟩
  obtain ⟨hL_ne, hL_head, hL_chain, hL_last⟩ := hpref r (le_refl r) (by omega)
  have htake_all : (List.finRange r).take r = List.finRange r := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hL_ne hL_head hL_chain hL_last
  have hwrap : H.Adj (Llist.getLast hL_ne) (Llist.head hL_ne) := by
    rw [hL_last, hL_head]
    have hstep := hnext ⟨r - 1, by omega⟩
    have hmod : (r - 1 + 1) % r = 0 := by
      rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    simpa [hmod] using hstep
  exact cycle_copy_of_chain (by omega) Llist hL_ne hLlist_len hLlist_nd hL_chain hwrap
theorem u_cycle_length_bounds
    {W : Type*}
    (H U : SimpleGraph W)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hU : ∀ u v : W, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H)
    {v : W} (w : U.Walk v v) (hw : w.IsCycle) :
    5 ≤ w.length ∧ ∀ k : ℕ, w.length ≠ 2 ^ k := by
  have hw3 : 3 ≤ w.length := hw.three_le_length
  have hcopyU : SimpleGraph.cycleGraph w.length ⊑ U := W2QuarticTri.copy_of_isCycle hw.three_le_length w hw rfl
  have hcopyH : SimpleGraph.cycleGraph w.length ⊑ H := by
    obtain ⟨f⟩ := hcopyU
    exact ⟨⟨⟨f.toHom.toFun, fun h => ((hU _ _).1 (f.toHom.map_rel h)).1⟩, f.injective⟩⟩
  have hne3 : w.length ≠ 3 := by
    intro h3
    rw [h3] at hcopyU
    obtain ⟨f⟩ := hcopyU
    have e01 : U.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    have e12 : U.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    have e20 : U.Adj (f 2) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
    exact ((hU _ _).1 e01).2 ⟨f 2, ((hU _ _).1 e20).1.symm, ((hU _ _).1 e12).1.symm⟩
  have hne4 : w.length ≠ 4 := by
    intro h4
    rw [h4] at hcopyH
    exact no_cycleGraph4_of_hc4 hc4 hcopyH
  have hge5 : 5 ≤ w.length := by omega
  refine ⟨hge5, fun k hk => ?_⟩
  by_cases hk3 : 3 ≤ k
  · rw [hk] at hcopyH
    exact hnopow k hk3 hcopyH
  · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> norm_num at hk <;> omega
theorem exists_quotient_with_cycle_switch_bounds_c5
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    (hconn : H.Connected)
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hT : ∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hU : ∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v)
    (hdeg2 : ∀ v : W, T.degree v = 2 ∧ U.degree v = 2)
    (hnopow : ∀ k : ℕ, 3 ≤ k → ¬ SimpleGraph.cycleGraph (2 ^ k) ⊑ H) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      0 < m ∧
      3 * m = Fintype.card W ∧
      Q.Connected ∧
      (∀ i : Fin m, (Finset.univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v) ∧
      (∀ i : Fin m, Q.degree i = 6) ∧
      (∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v) ∧
      (∀ i j : Fin m, Q.Adj i j → ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2) ∧
      (∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
        ∀ (x y : Fin r → W),
          (∀ i : Fin r, q (x i) = f i) →
          (∀ i : Fin r, q (y i) = f i) →
          (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
          let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
          (∀ L : ℕ, r + s ≤ L → L ≤ r + 2 * s → SimpleGraph.cycleGraph L ⊑ H) ∧
          (r = 3 → s = 2) ∧
          (r = 4 → s = 1) ∧
          (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
          (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
          (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) ∧
          (r = 8 → s = 1 ∨ s = 2 ∨ s = 3)) ∧
      (∀ (v : W) (w : U.Walk v v), w.IsCycle → 5 ≤ w.length ∧ ∀ k : ℕ, w.length ≠ 2 ^ k) := by
  classical
  have hno4 : ¬ SimpleGraph.cycleGraph 4 ⊑ H := no_cycleGraph4_of_hc4 hc4
  have hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H := hnopow 3 (by decide)
  have hno16 : ¬ SimpleGraph.cycleGraph 16 ⊑ H := hnopow 4 (by decide)
  have huniq := uniq_tri_of_degT_eq_two hT (fun v => (hdeg2 v).1)
  let rel : W → W → Prop := fun u v => u = v ∨ (H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u v (rfl | ⟨huv, w, huw, hwv⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, w, hwv.symm, huw.symm⟩
    · rintro u v z huv hvz
      rcases huv with rfl | ⟨huv_adj, w1, huw1, hw1v⟩
      · exact hvz
      · rcases hvz with rfl | ⟨hvz_adj, w2, hvw2, hw2z⟩
        · exact Or.inr ⟨huv_adj, w1, huw1, hw1v⟩
        · by_cases huz : u = z
          · exact Or.inl huz
          · obtain ⟨a, b, hva, hvb, hab, hv_uniq⟩ := huniq v
            have h1 := hv_uniq u w1 huv_adj.symm hw1v.symm huw1
            have h2 := hv_uniq z w2 hvz_adj hvw2 hw2z.symm
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (huz rfl).elim
            · exact Or.inr ⟨hab, v, hva.symm, hvb⟩
            · exact Or.inr ⟨hab.symm, v, hvb.symm, hva⟩
            · exact (huz rfl).elim
  let st : Setoid W := ⟨rel, hrel_equiv⟩
  let Q0 := Quotient st
  let m : ℕ := Fintype.card Q0
  let e : Q0 ≃ Fin m := Fintype.equivFin Q0
  let q : W → Fin m := fun u => e (Quotient.mk st u)
  have hq_iff : ∀ u v : W, q u = q v ↔ rel u v := by
    intro u v
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  have hq_surj : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hclass_adj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, _⟩
    · exact (huv rfl).elim
    · exact hadj
  have htri_same : ∀ {u v w : W}, H.Adj u v → H.Adj v w → H.Adj w u → q u = q v := by
    intro u v w huv hvw hwu
    exact (hq_iff u v).mpr (Or.inr ⟨huv, w, hwu.symm, hvw.symm⟩)
  have hfiber_tri : ∀ i : Fin m, ∃ a b c : W,
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      (univ.filter fun x : W => q x = i) = {a, b, c} := by
    intro i
    obtain ⟨u, rfl⟩ := hq_surj i
    obtain ⟨a, b, hua, hub, hab, hu_uniq⟩ := huniq u
    refine ⟨u, a, b, hua, hab, hub.symm, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [eq_comm, hq_iff u x]
    constructor
    · rintro (rfl | ⟨hux, w, huw, hwx⟩)
      · exact Or.inl rfl
      · rcases hu_uniq x w hux huw hwx.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨hua, b, hub, hab.symm⟩
      · exact Or.inr ⟨hub, a, hua, hab⟩
  have hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    obtain ⟨a, b, c, hab, hbc, hca, hset⟩ := hfiber_tri i
    rw [hset]
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have hac_ne : a ≠ c := (H.ne_of_adj hca).symm
    have hbc_ne : b ≠ c := H.ne_of_adj hbc
    rw [card_insert_of_notMem (by simp [hab_ne, hac_ne]),
      card_insert_of_notMem (by simp [hbc_ne]), card_singleton]
  have hm_pos : 0 < m := by
    obtain ⟨w0⟩ := ‹Nonempty W›
    have := (q w0).isLt
    omega
  have hcard_eq : 3 * m = Fintype.card W := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (univ : Finset W)) (t := (univ : Finset (Fin m)))
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at hsum
    rw [hsum]
    have hterm : ∀ i ∈ (univ : Finset (Fin m)), (univ.filter fun x : W => q x = i).card = 3 :=
      fun i _ => hfiber_card i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  have hH_iff_U : ∀ {u v : W}, q u ≠ q v → (H.Adj u v ↔ U.Adj u v) := by
    intro u v hne
    rw [hU]
    refine ⟨fun huv => ⟨huv, fun ⟨w, huw, hwv⟩ => hne (htri_same huv hwv.symm huw.symm)⟩, And.left⟩
  let Q : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v
    symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hedge_uniq : ∀ {i j : Fin m}, i ≠ j → ∀ {u1 u2 v1 v2 : W},
      q u1 = i → q u2 = i → q v1 = j → q v2 = j →
      H.Adj u1 v1 → H.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro i j hij u1 u2 v1 v2 hu1 hu2 hv1 hv2 e1 e2
    by_cases hu : u1 = u2
    · subst hu
      refine ⟨rfl, ?_⟩
      by_contra hv
      have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
      have hsame : q u1 = q v1 := htri_same e1 hv_adj e2.symm
      exact hij (hu1.symm.trans (hsame.trans hv1))
    · by_cases hv : v1 = v2
      · subst hv
        exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hsame : q u1 = q v1 := htri_same e1 e2.symm hu_adj.symm
        exact hij (hu1.symm.trans (hsame.trans hv1))
      · exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
        rcases hc4 u1 u2 v2 v1 hu_adj e2 hv_adj.symm e1.symm with h | h
        · exact hij (hu1.symm.trans ((congrArg q h).trans hv2))
        · exact hij (hu2.symm.trans ((congrArg q h).trans hv1))
  have hQ_deg : ∀ i : Fin m, Q.degree i = 6 := by
    intro i
    let C : Finset W := univ.filter fun x => q x = i
    have hC_card : C.card = 3 := hfiber_card i
    let E := C.sigma fun x => (H.neighborFinset x) \ C
    let g : (Σ _x : W, W) → Fin m := fun p => q p.2
    have hE_card : E.card = 6 := by
      rw [card_sigma]
      have hterm : ∀ x ∈ C, ((H.neighborFinset x) \ C).card = 2 := by
        intro x hx
        have hqx : q x = i := (mem_filter.mp hx).2
        have hsub : C.erase x ⊆ H.neighborFinset x := by
          intro y hy
          obtain ⟨hyx, hyC⟩ := mem_erase.mp hy
          have hqy : q y = i := (mem_filter.mp hyC).2
          exact (mem_neighborFinset H x y).2 (hclass_adj (hqx.trans hqy.symm) hyx.symm)
        have hsdiff : (H.neighborFinset x) \ C = (H.neighborFinset x) \ (C.erase x) := by
          ext y
          simp only [mem_sdiff, mem_erase, mem_neighborFinset]
          constructor
          · rintro ⟨hxy, hyC⟩
            exact ⟨hxy, fun ⟨_, h⟩ => hyC h⟩
          · rintro ⟨hxy, hnot⟩
            exact ⟨hxy, fun hyC => hnot ⟨(H.ne_of_adj hxy).symm, hyC⟩⟩
        rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
          h4 x, card_erase_of_mem hx, hC_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hC_card, smul_eq_mul]
    have hE_inj : Set.InjOn g (E : Set _) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      change q y1 = q y2 at heq
      simp only [E, C, mem_coe, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset] at h1 h2
      have hij : i ≠ q y1 := fun h => h1.2.2 h.symm
      obtain ⟨rfl, rfl⟩ := hedge_uniq hij h1.1 h2.1 rfl heq.symm h1.2.1 h2.2.1
      rfl
    have hE_img : E.image g = Q.neighborFinset i := by
      ext j
      simp only [mem_image, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset, E, C, g]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hxy, hyi⟩, rfl⟩
        exact ⟨fun h => hyi h.symm, x, y, hx, rfl, hxy⟩
      · rintro ⟨hij, x, y, hx, rfl, hxy⟩
        exact ⟨⟨x, y⟩, ⟨hx, hxy, hij.symm⟩, rfl⟩
    rw [← card_neighborFinset_eq_degree, ← hE_img, card_image_of_injOn hE_inj, hE_card]
  have hlift_q : ∀ (r : ℕ) (hr : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        ∀ L : ℕ, r + s ≤ L → L ≤ r + 2 * s → SimpleGraph.cycleGraph L ⊑ H := by
    intro r hr f hf_inj x y hqx hqy hnext s L hL_lo hL_hi
    have htri_f : ∀ i : Fin r, ∃ a b c : W,
        H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
        (univ.filter fun w : W => q w = f i) = {a, b, c} :=
      fun i => hfiber_tri (f i)
    choose a b c hab hbc hca hset using htri_f
    have hdisj : ∀ i j : Fin r, i ≠ j →
        ({a i, b i, c i} : Finset W) ∩ {a j, b j, c j} = ∅ := by
      intro i j hij
      rw [← hset i, ← hset j]
      ext w
      simp only [mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨hi, hj⟩
      exact hij (hf_inj (hi.symm.trans hj))
    have hx_mem : ∀ i : Fin r, x i ∈ ({a i, b i, c i} : Finset W) := by
      intro i
      rw [← hset i]
      exact mem_filter.mpr ⟨mem_univ _, hqx i⟩
    have hy_mem : ∀ i : Fin r, y i ∈ ({a i, b i, c i} : Finset W) := by
      intro i
      rw [← hset i]
      exact mem_filter.mpr ⟨mem_univ _, hqy i⟩
    exact cycle_lift_interval H hr a b c hab hbc hca hdisj x y hx_mem hy_mem hnext L hL_lo hL_hi
  have hQ_conn : Q.Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    refine SimpleGraph.Connected.mk fun i j => ?_
    obtain ⟨u, rfl⟩ := hq_surj i
    obtain ⟨v, rfl⟩ := hq_surj j
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      by_cases hqab : q a = q b
      · rw [hqab]; exact ih
      · have hqadj : Q.Adj (q a) (q b) := ⟨hqab, a, b, rfl, rfl, hab⟩
        exact hqadj.reachable.trans ih
  have hQ_adj_U : ∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v := by
    intro i j
    constructor
    · rintro ⟨hij, u, v, hu, hv, huv⟩
      exact ⟨hij, u, v, hu, hv, (hH_iff_U (by rw [hu, hv]; exact hij)).1 huv⟩
    · rintro ⟨hij, u, v, hu, hv, huv⟩
      exact ⟨hij, u, v, hu, hv, ((hU u v).1 huv).1⟩
  have hQ_uniq_U : ∀ i j : Fin m, Q.Adj i j →
      ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2 := by
    intro i j hqij
    obtain ⟨hij, u, v, hu, hv, huv⟩ := (hQ_adj_U i j).1 hqij
    refine ⟨(u, v), ⟨hu, hv, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    obtain ⟨rfl, rfl⟩ := hedge_uniq hij hu' hu hv' hv ((hU u' v').1 huv').1 ((hU u v).1 huv).1
    rfl
  have hq_T_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v := by
    intro u v; rw [hq_iff u v, hT u v]
  refine ⟨m, Q, inferInstance, q, hm_pos, hcard_eq, hQ_conn, hfiber_card, hq_T_iff, hQ_deg,
    hQ_adj_U, hQ_uniq_U, ?_, ?_⟩
  · intro r hr f hf_inj x y hqx hqy hnext
    dsimp only
    let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
    have hlift := hlift_q r hr f hf_inj x y hqx hqy hnext
    have hs_le : s ≤ r := by
      calc s ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
        _ = r := by simp
    refine ⟨hlift, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hr3
      subst hr3
      by_contra hnot
      have hcases : s = 0 ∨ s = 1 ∨ s = 3 := by omega
      rcases hcases with h0 | h1 | h3
      · have hall : ∀ i : Fin 3, x i = y i := by
          intro i
          by_contra hne
          have hpos : 0 < s := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hne⟩⟩
          omega
        have e01 : H.Adj (x 0) (x 1) := by
          have := hnext 0; rwa [← hall 0] at this
        have e12 : H.Adj (x 1) (x 2) := by
          have := hnext 1; rwa [← hall 1] at this
        have e20 : H.Adj (x 2) (x 0) := by
          have := hnext 2; rwa [← hall 2] at this
        have hsame : q (x 0) = q (x 1) := htri_same e01 e12 e20
        rw [hqx 0, hqx 1] at hsame
        exact (by decide : (0 : Fin 3) ≠ 1) (hf_inj hsame)
      · exact hno4 (hlift 4 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
    · intro hr4
      subst hr4
      by_contra hnot
      have hcases : s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases hcases with h0 | h2 | h3 | h4'
      · exact hno4 (hlift 4 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
    · intro hr5
      by_contra hnot
      have hcases : s = 2 ∨ s = 3 := by omega
      rcases hcases with h2 | h3
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
    · intro hr6
      by_contra hnot
      have hcases : s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 := by omega
      rcases hcases with h1 | h2 | h5 | h6
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
    · intro hr7
      by_contra hnot
      have hcases : s = 1 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hcases with h1 | h5 | h6 | h7
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
    · intro hr8
      by_contra hnot
      have hcases : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
      rcases hcases with h0 | h4' | h5 | h6 | h7 | h8
      · exact hno8 (hlift 8 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
      · exact hno16 (hlift 16 (by omega) (by omega))
  · intro v w hw
    exact u_cycle_length_bounds H U hc4 hU hnopow w hw
end W2QuarticC5CycleLift

namespace W2MixedC5Quotient
open SimpleGraph Finset
private theorem no_cycleGraph4_of_hc4
    {W : Type*} {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e12 : H.Adj (f 1) (f 2) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e23 : H.Adj (f 2) (f 3) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  have e30 : H.Adj (f 3) (f 0) := f.toHom.map_rel (by rw [cycleGraph_adj']; decide)
  rcases hc4 _ _ _ _ e01 e12 e23 e30 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)
private theorem append_chain
    {W : Type*} {H : SimpleGraph W} {L1 L2 : List W}
    (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj)
    (hedge : H.Adj (L1.getLast h1) (L2.head h2)) :
    (L1 ++ L2).IsChain H.Adj := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, ?_⟩
  intro a ha b hb
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hedge
private theorem seg_exists
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    (hadj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v)
    (hthird : ∀ {u v : W}, q u = q v → u ≠ v →
      ∃ w : W, q w = q u ∧ w ≠ u ∧ w ≠ v ∧ H.Adj u w ∧ H.Adj w v)
    {i : Fin m} {u v : W} (hu : q u = i) (hv : q v = i) (len : ℕ)
    (hlen : (u = v ∧ len = 1) ∨ (u ≠ v ∧ (len = 2 ∨ len = 3))) :
    ∃ (L : List W) (hne : L ≠ []),
      L.length = len ∧
      L.head hne = u ∧
      L.getLast hne = v ∧
      L.Nodup ∧
      L.IsChain H.Adj ∧
      ∀ x ∈ L, q x = i := by
  rcases hlen with ⟨rfl, rfl⟩ | ⟨huv, rfl | rfl⟩
  · refine ⟨[u], List.cons_ne_nil _ _, rfl, rfl, rfl, List.nodup_singleton u,
      List.isChain_singleton u, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    exact hx ▸ hu
  · refine ⟨[u, v], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [huv]
    · exact List.IsChain.cons_cons (hadj (hu.trans hv.symm) huv) (List.isChain_singleton v)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
  · obtain ⟨w, hqw, hwu, hwv, huw, hwv_adj⟩ := hthird (hu.trans hv.symm) huv
    refine ⟨[u, w, v], List.cons_ne_nil _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [hwu.symm, huv, hwv]
    · exact List.IsChain.cons_cons huw
        (List.IsChain.cons_cons hwv_adj (List.isChain_singleton v))
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu
      · exact hqw.trans hu
      · exact hv
private theorem cycle_of_three_segs
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    {i1 i2 i3 : Fin m} (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h31 : i3 ≠ i1)
    {L1 L2 L3 : List W} {l1 l2 l3 : ℕ}
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ []) (hne3 : L3 ≠ [])
    (hlen1 : L1.length = l1) (hlen2 : L2.length = l2) (hlen3 : L3.length = l3)
    (hge3 : 3 ≤ l1 + l2 + l3)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hnd3 : L3.Nodup)
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj) (hc3 : L3.IsChain H.Adj)
    (hq1 : ∀ x ∈ L1, q x = i1) (hq2 : ∀ x ∈ L2, q x = i2) (hq3 : ∀ x ∈ L3, q x = i3)
    (e12 : H.Adj (L1.getLast hne1) (L2.head hne2))
    (e23 : H.Adj (L2.getLast hne2) (L3.head hne3))
    (e31 : H.Adj (L3.getLast hne3) (L1.head hne1)) :
    cycleGraph (l1 + l2 + l3) ⊑ H := by
  have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hne123 : (L1 ++ L2) ++ L3 ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
  have hlen : ((L1 ++ L2) ++ L3).length = l1 + l2 + l3 := by
    simp [hlen1, hlen2, hlen3]
    omega
  have hnd12 : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => h12 ?_⟩
    rw [← hq1 x hx1, hxy, hq2 y hx2]
  have hnd123 : ((L1 ++ L2) ++ L3).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => ?_⟩
    rw [List.mem_append] at hx12
    rcases hx12 with hx1 | hx2
    · exact h31 ((hq3 y hx3).symm.trans (hxy ▸ hq1 x hx1))
    · exact h23 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq3 y hx3))
  have hc12 : (L1 ++ L2).IsChain H.Adj := append_chain hne1 hne2 hc1 hc2 e12
  have hc123 : ((L1 ++ L2) ++ L3).IsChain H.Adj := by
    refine append_chain hne12 hne3 hc12 hc3 ?_
    rwa [List.getLast_append_of_ne_nil _ hne2]
  have hwrap : H.Adj (((L1 ++ L2) ++ L3).getLast hne123) (((L1 ++ L2) ++ L3).head hne123) := by
    rw [List.getLast_append_of_ne_nil _ hne3, List.head_append_of_ne_nil hne12,
      List.head_append_of_ne_nil hne1]
    exact e31
  exact W2CactusQuotient.cycle_copy_of_chain hge3 ((L1 ++ L2) ++ L3) hne123 hlen hnd123 hc123 hwrap
private theorem cycle_of_four_segs
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {q : W → Fin m}
    {i1 i2 i3 i4 : Fin m}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    {L1 L2 L3 L4 : List W} {l1 l2 l3 l4 : ℕ}
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ []) (hne3 : L3 ≠ []) (hne4 : L4 ≠ [])
    (hlen1 : L1.length = l1) (hlen2 : L2.length = l2)
    (hlen3 : L3.length = l3) (hlen4 : L4.length = l4)
    (hge3 : 3 ≤ l1 + l2 + l3 + l4)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hnd3 : L3.Nodup) (hnd4 : L4.Nodup)
    (hc1 : L1.IsChain H.Adj) (hc2 : L2.IsChain H.Adj)
    (hc3 : L3.IsChain H.Adj) (hc4_c : L4.IsChain H.Adj)
    (hq1 : ∀ x ∈ L1, q x = i1) (hq2 : ∀ x ∈ L2, q x = i2)
    (hq3 : ∀ x ∈ L3, q x = i3) (hq4 : ∀ x ∈ L4, q x = i4)
    (e12 : H.Adj (L1.getLast hne1) (L2.head hne2))
    (e23 : H.Adj (L2.getLast hne2) (L3.head hne3))
    (e34 : H.Adj (L3.getLast hne3) (L4.head hne4))
    (e41 : H.Adj (L4.getLast hne4) (L1.head hne1)) :
    cycleGraph (l1 + l2 + l3 + l4) ⊑ H := by
  have hne12 : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
  have hne123 : (L1 ++ L2) ++ L3 ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
  have hne1234 : ((L1 ++ L2) ++ L3) ++ L4 ≠ [] := List.append_ne_nil_of_left_ne_nil hne123 _
  have hlen : (((L1 ++ L2) ++ L3) ++ L4).length = l1 + l2 + l3 + l4 := by
    simp [hlen1, hlen2, hlen3, hlen4]
    omega
  have hnd12 : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun x hx1 y hx2 hxy => h12 ?_⟩
    rw [← hq1 x hx1, hxy, hq2 y hx2]
  have hnd123 : ((L1 ++ L2) ++ L3).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => ?_⟩
    rw [List.mem_append] at hx12
    rcases hx12 with hx1 | hx2
    · exact h13 ((hq1 x hx1).symm.trans (hxy.symm ▸ hq3 y hx3))
    · exact h23 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq3 y hx3))
  have hnd1234 : (((L1 ++ L2) ++ L3) ++ L4).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd123, hnd4, fun x hx123 y hx4 hxy => ?_⟩
    rw [List.mem_append, List.mem_append] at hx123
    rcases hx123 with (hx1 | hx2) | hx3
    · exact h14 ((hq1 x hx1).symm.trans (hxy.symm ▸ hq4 y hx4))
    · exact h24 ((hq2 x hx2).symm.trans (hxy.symm ▸ hq4 y hx4))
    · exact h34 ((hq3 x hx3).symm.trans (hxy.symm ▸ hq4 y hx4))
  have hc12 : (L1 ++ L2).IsChain H.Adj := append_chain hne1 hne2 hc1 hc2 e12
  have hc123 : ((L1 ++ L2) ++ L3).IsChain H.Adj := by
    refine append_chain hne12 hne3 hc12 hc3 ?_
    rwa [List.getLast_append_of_ne_nil _ hne2]
  have hc1234 : (((L1 ++ L2) ++ L3) ++ L4).IsChain H.Adj := by
    refine append_chain hne123 hne4 hc123 hc4_c ?_
    rwa [List.getLast_append_of_ne_nil _ hne3]
  have hwrap : H.Adj ((((L1 ++ L2) ++ L3) ++ L4).getLast hne1234)
      ((((L1 ++ L2) ++ L3) ++ L4).head hne1234) := by
    rw [List.getLast_append_of_ne_nil _ hne4, List.head_append_of_ne_nil hne123,
      List.head_append_of_ne_nil hne12, List.head_append_of_ne_nil hne1]
    exact e41
  exact W2CactusQuotient.cycle_copy_of_chain hge3 (((L1 ++ L2) ++ L3) ++ L4) hne1234 hlen hnd1234 hc1234 hwrap
private theorem reachable_map_quotient
    {W : Type*} {H : SimpleGraph W} {m : ℕ} {Q : SimpleGraph (Fin m)}
    (q : W → Fin m)
    (hstep : ∀ u v : W, H.Adj u v → q u = q v ∨ Q.Adj (q u) (q v))
    {u v : W} (h : H.Reachable u v) : Q.Reachable (q u) (q v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hstep a b hab with heq | hadj
    · rwa [heq]
    · exact hadj.reachable.trans ih
theorem exists_mixed_quotient_c5
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hno_bow : ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a))
    (htri : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)
    (htfv : ∃ v : W, ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      Q.Connected ∧
      (∀ v : Fin m, Q.degree v = 4 ∨ Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 6) ∧
      (∃ v : Fin m, Q.degree v = 4) ∧
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W ∧
      (∀ i : Fin m, Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ i : Fin m, Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1) ∧
      (∀ i j : Fin m, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v) ∧
      (∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 →
        16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3) ∧
      (∀ i1 i2 i3 i4 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 →
        i1 ≠ i3 → i2 ≠ i4 →
        Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6) := by
  classical
  have hno4 : ¬ cycleGraph 4 ⊑ H := no_cycleGraph4_of_hc4 hc4
  let rel : W → W → Prop := fun u v => u = v ∨ (H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v)
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u v (rfl | ⟨huv, w, huw, hwv⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, w, hwv.symm, huw.symm⟩
    · rintro u v z huv hvz
      rcases huv with rfl | ⟨huv_adj, w1, huw1, hw1v⟩
      · exact hvz
      · rcases hvz with rfl | ⟨hvz_adj, w2, hvw2, hw2z⟩
        · exact Or.inr ⟨huv_adj, w1, huw1, hw1v⟩
        · by_cases huz : u = z
          · exact Or.inl huz
          · rcases hno_bow v u w1 z w2 huv_adj.symm hw1v.symm huw1 hvz_adj hvw2 hw2z.symm with
              ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (huz rfl).elim
            · exact Or.inr ⟨huw1, v, huv_adj, hw1v.symm⟩
  let st : Setoid W := ⟨rel, hrel_equiv⟩
  let Q0 := Quotient st
  let m : ℕ := Fintype.card Q0
  let e : Q0 ≃ Fin m := Fintype.equivFin Q0
  let q : W → Fin m := fun u => e (Quotient.mk st u)
  have hq_iff : ∀ u v : W, q u = q v ↔ rel u v := by
    intro u v
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  have hq_surj : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hclass_adj : ∀ {u v : W}, q u = q v → u ≠ v → H.Adj u v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, _⟩
    · exact (huv rfl).elim
    · exact hadj
  have hclass_third : ∀ {u v : W}, q u = q v → u ≠ v →
      ∃ w : W, q w = q u ∧ w ≠ u ∧ w ≠ v ∧ H.Adj u w ∧ H.Adj w v := by
    intro u v hq huv
    rcases (hq_iff u v).mp hq with rfl | ⟨hadj, w, huw, hwv⟩
    · exact (huv rfl).elim
    · refine ⟨w, ?_, (H.ne_of_adj huw).symm, H.ne_of_adj hwv, huw, hwv⟩
      exact (hq_iff w u).mpr (Or.inr ⟨huw.symm, v, hwv, hadj.symm⟩)
  have htri_same : ∀ {u v w : W}, H.Adj u v → H.Adj v w → H.Adj w u → q u = q v := by
    intro u v w huv hvw hwu
    exact (hq_iff u v).mpr (Or.inr ⟨huv, w, hwu.symm, hvw.symm⟩)
  have hfiber_dich : ∀ i : Fin m,
      (univ.filter fun x : W => q x = i).card = 1 ∨
      (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    obtain ⟨u, rfl⟩ := hq_surj i
    by_cases htu : ∃ a b : W, H.Adj u a ∧ H.Adj u b ∧ H.Adj a b
    · right
      obtain ⟨a, b, hua, hub, hab⟩ := htu
      have hset : (univ.filter fun x : W => q x = q u) = {u, a, b} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [eq_comm, hq_iff u x]
        constructor
        · rintro (rfl | ⟨hux, w, huw, hwx⟩)
          · exact Or.inl rfl
          · rcases hno_bow u a b x w hua hub hab hux huw hwx.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hua, b, hub, hab.symm⟩
          · exact Or.inr ⟨hub, a, hua, hab⟩
      rw [hset]
      have hua_ne : u ≠ a := H.ne_of_adj hua
      have hub_ne : u ≠ b := H.ne_of_adj hub
      have hab_ne : a ≠ b := H.ne_of_adj hab
      rw [card_insert_of_notMem (by simp [hua_ne, hub_ne]),
        card_insert_of_notMem (by simp [hab_ne]), card_singleton]
    · left
      have hset : (univ.filter fun x : W => q x = q u) = {u} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [eq_comm, hq_iff u x]
        constructor
        · rintro (rfl | ⟨hux, w, huw, hwx⟩)
          · rfl
          · exact (htu ⟨x, w, hux, huw, hwx.symm⟩).elim
        · rintro rfl
          exact Or.inl rfl
      rw [hset, card_singleton]
  let Q : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v
    symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hedge_uniq : ∀ {i j : Fin m}, i ≠ j → ∀ {u1 u2 v1 v2 : W},
      q u1 = i → q u2 = i → q v1 = j → q v2 = j →
      H.Adj u1 v1 → H.Adj u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro i j hij u1 u2 v1 v2 hu1 hu2 hv1 hv2 e1 e2
    by_cases hu : u1 = u2
    · subst hu
      refine ⟨rfl, ?_⟩
      by_contra hv
      have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
      have hsame : q u1 = q v1 := htri_same e1 hv_adj e2.symm
      exact hij (hu1.symm.trans (hsame.trans hv1))
    · by_cases hv : v1 = v2
      · subst hv
        exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hsame : q u1 = q v1 := htri_same e1 e2.symm hu_adj.symm
        exact hij (hu1.symm.trans (hsame.trans hv1))
      · exfalso
        have hu_adj : H.Adj u1 u2 := hclass_adj (hu1.trans hu2.symm) hu
        have hv_adj : H.Adj v1 v2 := hclass_adj (hv1.trans hv2.symm) hv
        rcases hc4 u1 u2 v2 v1 hu_adj e2 hv_adj.symm e1.symm with h | h
        · exact hij (hu1.symm.trans ((congrArg q h).trans hv2))
        · exact hij (hu2.symm.trans ((congrArg q h).trans hv1))
  have hQ_deg_of_fiber : ∀ i : Fin m,
      ((univ.filter fun x : W => q x = i).card = 1 → Q.degree i = 4) ∧
      ((univ.filter fun x : W => q x = i).card = 3 → Q.degree i = 6) := by
    intro i
    let C : Finset W := univ.filter fun x => q x = i
    let E := C.sigma fun x => (H.neighborFinset x) \ C
    let f : (Σ _x : W, W) → Fin m := fun p => q p.2
    have hE_inj : Set.InjOn f (E : Set _) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      change q y1 = q y2 at heq
      simp only [E, C, mem_coe, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset] at h1 h2
      have hij : i ≠ q y1 := fun h => h1.2.2 h.symm
      obtain ⟨rfl, rfl⟩ := hedge_uniq hij h1.1 h2.1 rfl heq.symm h1.2.1 h2.2.1
      rfl
    have hE_img : E.image f = Q.neighborFinset i := by
      ext j
      simp only [mem_image, mem_sigma, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_neighborFinset, E, C, f]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hxy, hyi⟩, rfl⟩
        exact ⟨fun h => hyi h.symm, x, y, hx, rfl, hxy⟩
      · rintro ⟨hij, x, y, hx, rfl, hxy⟩
        exact ⟨⟨x, y⟩, ⟨hx, hxy, hij.symm⟩, rfl⟩
    have hdeg_eq : Q.degree i = E.card := by
      rw [← card_neighborFinset_eq_degree, ← hE_img, card_image_of_injOn hE_inj]
    have hterm_general : ∀ x ∈ C, ((H.neighborFinset x) \ C).card = 5 - C.card := by
      intro x hx
      have hqx : q x = i := (mem_filter.mp hx).2
      have hsub : C.erase x ⊆ H.neighborFinset x := by
        intro y hy
        obtain ⟨hyx, hyC⟩ := mem_erase.mp hy
        have hqy : q y = i := (mem_filter.mp hyC).2
        exact (mem_neighborFinset H x y).2 (hclass_adj (hqx.trans hqy.symm) hyx.symm)
      have hsdiff : (H.neighborFinset x) \ C = (H.neighborFinset x) \ (C.erase x) := by
        ext y
        simp only [mem_sdiff, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hxy, hyC⟩
          exact ⟨hxy, fun ⟨_, h⟩ => hyC h⟩
        · rintro ⟨hxy, hnot⟩
          exact ⟨hxy, fun hyC => hnot ⟨(H.ne_of_adj hxy).symm, hyC⟩⟩
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
        h4 x, card_erase_of_mem hx]
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    constructor
    · intro hC1
      rw [hdeg_eq, card_sigma]
      have hsum : ∑ x ∈ C, ((H.neighborFinset x) \ C).card = ∑ _x ∈ C, 4 :=
        Finset.sum_congr rfl (fun x hx => by rw [hterm_general x hx, hC1])
      rw [hsum, sum_const, hC1, smul_eq_mul]
    · intro hC3
      rw [hdeg_eq, card_sigma]
      have hsum : ∑ x ∈ C, ((H.neighborFinset x) \ C).card = ∑ _x ∈ C, 2 :=
        Finset.sum_congr rfl (fun x hx => by rw [hterm_general x hx, hC3])
      rw [hsum, sum_const, hC3, smul_eq_mul]
  have hQ_deg : ∀ i : Fin m, Q.degree i = 4 ∨ Q.degree i = 6 := by
    intro i
    rcases hfiber_dich i with h1 | h3
    · exact Or.inl ((hQ_deg_of_fiber i).1 h1)
    · exact Or.inr ((hQ_deg_of_fiber i).2 h3)
  have hfiber_iff_deg6 : ∀ i : Fin m,
      Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3 := by
    intro i
    constructor
    · intro hd
      rcases hfiber_dich i with h1 | h3
      · have := (hQ_deg_of_fiber i).1 h1; omega
      · exact h3
    · exact (hQ_deg_of_fiber i).2
  have hfiber_iff_deg4 : ∀ i : Fin m,
      Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1 := by
    intro i
    constructor
    · intro hd
      rcases hfiber_dich i with h1 | h3
      · exact h1
      · have := (hQ_deg_of_fiber i).2 h3; omega
    · exact (hQ_deg_of_fiber i).1
  have hQ_has6 : ∃ i : Fin m, Q.degree i = 6 := by
    obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    refine ⟨q a, (hfiber_iff_deg6 (q a)).2 ?_⟩
    rcases hfiber_dich (q a) with h1 | h3
    · exfalso
      have ha : a ∈ univ.filter fun x : W => q x = q a := by simp
      have hb : b ∈ univ.filter fun x : W => q x = q a := by
        simp [eq_comm, htri_same hab hbc hca]
      have heq : a = b := Finset.card_le_one.mp (by omega) a ha b hb
      exact H.ne_of_adj hab heq
    · exact h3
  have hQ_has4 : ∃ i : Fin m, Q.degree i = 4 := by
    obtain ⟨v, hv⟩ := htfv
    refine ⟨q v, (hfiber_iff_deg4 (q v)).2 ?_⟩
    have hset : (univ.filter fun x : W => q x = q v) = {v} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [eq_comm, hq_iff v x]
      constructor
      · rintro (rfl | ⟨hvx, w, hvw, hwx⟩)
        · rfl
        · exact (hv x w hvx hvw hwx.symm).elim
      · rintro rfl
        exact Or.inl rfl
    rw [hset, card_singleton]
  have hQ_conn : Q.Connected := by
    have hneQ : Nonempty (Fin m) := by
      obtain ⟨i, _⟩ := hQ_has6
      exact ⟨i⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, rfl⟩ := hq_surj i
    obtain ⟨v, rfl⟩ := hq_surj j
    exact reachable_map_quotient q (fun a b hab => by
      by_cases heq : q a = q b
      · exact Or.inl heq
      · exact Or.inr ⟨heq, a, b, rfl, rfl, hab⟩) (hconn u v)
  have hcard_eq :
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
        (univ.filter fun v : Fin m => Q.degree v = 4).card = Fintype.card W := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (univ : Finset W)) (t := (univ : Finset (Fin m)))
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at hsum
    have hpart : (univ : Finset (Fin m)) =
        (univ.filter fun v : Fin m => Q.degree v = 6) ∪
        (univ.filter fun v : Fin m => Q.degree v = 4) := by
      ext v
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      rcases hQ_deg v with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hdisj64 : Disjoint (univ.filter fun v : Fin m => Q.degree v = 6)
        (univ.filter fun v : Fin m => Q.degree v = 4) := by
      rw [Finset.disjoint_left]
      intro v hv6 hv4
      have h6 := (mem_filter.mp hv6).2
      have h4' := (mem_filter.mp hv4).2
      omega
    have hs6 : ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 6),
        (univ.filter fun x : W => q x = i).card =
        3 * (univ.filter fun v : Fin m => Q.degree v = 6).card := by
      rw [Finset.sum_congr rfl (fun i hi => (hfiber_iff_deg6 i).1 (mem_filter.mp hi).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 4),
        (univ.filter fun x : W => q x = i).card =
        (univ.filter fun v : Fin m => Q.degree v = 4).card := by
      rw [Finset.sum_congr rfl (fun i hi => (hfiber_iff_deg4 i).1 (mem_filter.mp hi).2),
        Finset.sum_const, smul_eq_mul, mul_one]
    calc
      3 * (univ.filter fun v : Fin m => Q.degree v = 6).card +
          (univ.filter fun v : Fin m => Q.degree v = 4).card
          = ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 6),
              (univ.filter fun x : W => q x = i).card +
            ∑ i ∈ univ.filter (fun v : Fin m => Q.degree v = 4),
              (univ.filter fun x : W => q x = i).card := by rw [hs6, hs4]
      _ = ∑ i ∈ (univ.filter fun v : Fin m => Q.degree v = 6) ∪
              (univ.filter fun v : Fin m => Q.degree v = 4),
              (univ.filter fun x : W => q x = i).card := (Finset.sum_union hdisj64).symm
      _ = ∑ i ∈ (univ : Finset (Fin m)), (univ.filter fun x : W => q x = i).card := by rw [← hpart]
      _ = Fintype.card W := hsum.symm
  have hswitch_deg6 : ∀ {i : Fin m} {x y : W}, q x = i → q y = i → x ≠ y → Q.degree i = 6 := by
    intro i x y hx hy hxy
    rcases hQ_deg i with hd4 | hd6
    · exfalso
      have h1 := (hfiber_iff_deg4 i).1 hd4
      exact hxy (Finset.card_le_one.mp (le_of_eq h1) x (by simp [hx]) y (by simp [hy]))
    · exact hd6
  have hQ_tri_deg : ∀ i1 i2 i3 : Fin m, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 →
      16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3 := by
    intro i1 i2 i3 h12_q h23_q h31_q
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h31, e3, f1, he3, hf1, e31⟩ := h31_q
    have hseg3 : ∀ l1 l2 l3 : ℕ,
        ((f1 = a1 ∧ l1 = 1) ∨ (f1 ≠ a1 ∧ (l1 = 2 ∨ l1 = 3))) →
        ((b2 = c2 ∧ l2 = 1) ∨ (b2 ≠ c2 ∧ (l2 = 2 ∨ l2 = 3))) →
        ((d3 = e3 ∧ l3 = 1) ∨ (d3 ≠ e3 ∧ (l3 = 2 ∨ l3 = 3))) →
        3 ≤ l1 + l2 + l3 →
        cycleGraph (l1 + l2 + l3) ⊑ H := by
      intro l1 l2 l3 hl1 hl2 hl3 hge3
      obtain ⟨L1, hne1, hlen1, hh1, hl1', hnd1, hch1, hq1⟩ :=
        seg_exists hclass_adj hclass_third hf1 ha1 l1 hl1
      obtain ⟨L2, hne2, hlen2, hh2, hl2', hnd2, hch2, hq2⟩ :=
        seg_exists hclass_adj hclass_third hb2 hc2 l2 hl2
      obtain ⟨L3, hne3, hlen3, hh3, hl3', hnd3, hch3, hq3⟩ :=
        seg_exists hclass_adj hclass_third hd3 he3 l3 hl3
      exact cycle_of_three_segs h12 h23 h31 hne1 hne2 hne3 hlen1 hlen2 hlen3 hge3
        hnd1 hnd2 hnd3 hch1 hch2 hch3 hq1 hq2 hq3
        (by rw [hl1', hh2]; exact e12)
        (by rw [hl2', hh3]; exact e23)
        (by rw [hl3', hh1]; exact e31)
    let k1 : ℕ := if f1 = a1 then 0 else 1
    let k2 : ℕ := if b2 = c2 then 0 else 1
    let k3 : ℕ := if d3 = e3 then 0 else 1
    have hv1 : (f1 = a1 ∧ 1 + k1 = 1) ∨ (f1 ≠ a1 ∧ (1 + k1 = 2 ∨ 1 + k1 = 3)) := by
      by_cases h : f1 = a1 <;> simp [k1, h]
    have hv2 : (b2 = c2 ∧ 1 + k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + k2 = 2 ∨ 1 + k2 = 3)) := by
      by_cases h : b2 = c2 <;> simp [k2, h]
    have hv3 : (d3 = e3 ∧ 1 + k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + k3 = 2 ∨ 1 + k3 = 3)) := by
      by_cases h : d3 = e3 <;> simp [k3, h]
    have hk1 : k1 ≤ 1 := by by_cases h : f1 = a1 <;> simp [k1, h]
    have hk2 : k2 ≤ 1 := by by_cases h : b2 = c2 <;> simp [k2, h]
    have hk3 : k3 ≤ 1 := by by_cases h : d3 = e3 <;> simp [k3, h]
    have hD : k1 + k2 + k3 = 0 ∨ k1 + k2 + k3 = 1 ∨ k1 + k2 + k3 = 2 ∨ k1 + k2 + k3 = 3 := by
      omega
    rcases hD with hD0 | hD1 | hD2 | hD3
    · exfalso
      have eq1 : f1 = a1 := by by_contra h; simp [k1, h] at hD0
      have eq2 : b2 = c2 := by by_contra h; simp [k2, h] at hD0
      have eq3 : d3 = e3 := by by_contra h; simp [k3, h] at hD0
      subst eq1 eq2 eq3
      exact h12 (ha1.symm.trans ((htri_same e12 e23 e31).trans hb2))
    · exfalso
      have hsum : (1 + k1) + (1 + k2) + (1 + k3) = 4 := by omega
      have hcyc := hseg3 (1 + k1) (1 + k2) (1 + k3) hv1 hv2 hv3 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · have hd1 : 4 + 2 * k1 ≤ Q.degree i1 := by
        by_cases h : f1 = a1
        · rcases hQ_deg i1 with hd | hd <;> simp [k1, h, hd]
        · have := hswitch_deg6 hf1 ha1 h; simp [k1, h, this]
      have hd2 : 4 + 2 * k2 ≤ Q.degree i2 := by
        by_cases h : b2 = c2
        · rcases hQ_deg i2 with hd | hd <;> simp [k2, h, hd]
        · have := hswitch_deg6 hb2 hc2 h; simp [k2, h, this]
      have hd3 : 4 + 2 * k3 ≤ Q.degree i3 := by
        by_cases h : d3 = e3
        · rcases hQ_deg i3 with hd | hd <;> simp [k3, h, hd]
        · have := hswitch_deg6 hd3 he3 h; simp [k3, h, this]
      omega
    · exfalso
      have ne1 : f1 ≠ a1 := by intro h; simp [k1, h] at hD3; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD3; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD3; omega
      exact hno8 (hseg3 3 3 2 (Or.inr ⟨ne1, Or.inr rfl⟩) (Or.inr ⟨ne2, Or.inr rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (by omega))
  have hQ_c4_deg : ∀ i1 i2 i3 i4 : Fin m,
      Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 →
      i1 ≠ i3 → i2 ≠ i4 →
      Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6 := by
    intro i1 i2 i3 i4 h12_q h23_q h34_q h41_q h13 h24
    obtain ⟨h12, a1, b2, ha1, hb2, e12⟩ := h12_q
    obtain ⟨h23, c2, d3, hc2, hd3, e23⟩ := h23_q
    obtain ⟨h34, e3, f4, he3, hf4, e34⟩ := h34_q
    obtain ⟨h41, g4, h1, hg4, hh1, e41⟩ := h41_q
    have hseg4 : ∀ l1 l2 l3 l4 : ℕ,
        ((h1 = a1 ∧ l1 = 1) ∨ (h1 ≠ a1 ∧ (l1 = 2 ∨ l1 = 3))) →
        ((b2 = c2 ∧ l2 = 1) ∨ (b2 ≠ c2 ∧ (l2 = 2 ∨ l2 = 3))) →
        ((d3 = e3 ∧ l3 = 1) ∨ (d3 ≠ e3 ∧ (l3 = 2 ∨ l3 = 3))) →
        ((f4 = g4 ∧ l4 = 1) ∨ (f4 ≠ g4 ∧ (l4 = 2 ∨ l4 = 3))) →
        3 ≤ l1 + l2 + l3 + l4 →
        cycleGraph (l1 + l2 + l3 + l4) ⊑ H := by
      intro l1 l2 l3 l4 hl1 hl2 hl3 hl4 hge3
      obtain ⟨L1, hne1, hlen1, hh1', hl1', hnd1, hch1, hq1⟩ :=
        seg_exists hclass_adj hclass_third hh1 ha1 l1 hl1
      obtain ⟨L2, hne2, hlen2, hh2', hl2', hnd2, hch2, hq2⟩ :=
        seg_exists hclass_adj hclass_third hb2 hc2 l2 hl2
      obtain ⟨L3, hne3, hlen3, hh3', hl3', hnd3, hch3, hq3⟩ :=
        seg_exists hclass_adj hclass_third hd3 he3 l3 hl3
      obtain ⟨L4, hne4, hlen4, hh4', hl4', hnd4, hch4, hq4⟩ :=
        seg_exists hclass_adj hclass_third hf4 hg4 l4 hl4
      exact cycle_of_four_segs h12 h13 h41.symm h23 h24 h34
        hne1 hne2 hne3 hne4 hlen1 hlen2 hlen3 hlen4 hge3
        hnd1 hnd2 hnd3 hnd4 hch1 hch2 hch3 hch4 hq1 hq2 hq3 hq4
        (by rw [hl1', hh2']; exact e12)
        (by rw [hl2', hh3']; exact e23)
        (by rw [hl3', hh4']; exact e34)
        (by rw [hl4', hh1']; exact e41)
    let k1 : ℕ := if h1 = a1 then 0 else 1
    let k2 : ℕ := if b2 = c2 then 0 else 1
    let k3 : ℕ := if d3 = e3 then 0 else 1
    let k4 : ℕ := if f4 = g4 then 0 else 1
    have hv1 : (h1 = a1 ∧ 1 + k1 = 1) ∨ (h1 ≠ a1 ∧ (1 + k1 = 2 ∨ 1 + k1 = 3)) := by
      by_cases h : h1 = a1 <;> simp [k1, h]
    have hv2 : (b2 = c2 ∧ 1 + k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + k2 = 2 ∨ 1 + k2 = 3)) := by
      by_cases h : b2 = c2 <;> simp [k2, h]
    have hv3 : (d3 = e3 ∧ 1 + k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + k3 = 2 ∨ 1 + k3 = 3)) := by
      by_cases h : d3 = e3 <;> simp [k3, h]
    have hv4 : (f4 = g4 ∧ 1 + k4 = 1) ∨ (f4 ≠ g4 ∧ (1 + k4 = 2 ∨ 1 + k4 = 3)) := by
      by_cases h : f4 = g4 <;> simp [k4, h]
    have hk1 : k1 ≤ 1 := by by_cases h : h1 = a1 <;> simp [k1, h]
    have hk2 : k2 ≤ 1 := by by_cases h : b2 = c2 <;> simp [k2, h]
    have hk3 : k3 ≤ 1 := by by_cases h : d3 = e3 <;> simp [k3, h]
    have hk4 : k4 ≤ 1 := by by_cases h : f4 = g4 <;> simp [k4, h]
    have hD : k1 + k2 + k3 + k4 = 0 ∨ k1 + k2 + k3 + k4 = 1 ∨
        k1 + k2 + k3 + k4 = 2 ∨ k1 + k2 + k3 + k4 = 3 ∨ k1 + k2 + k3 + k4 = 4 := by
      omega
    rcases hD with hD0 | hD1 | hD2 | hD3 | hD4
    · exfalso
      have hsum : (1 + k1) + (1 + k2) + (1 + k3) + (1 + k4) = 4 := by omega
      have hcyc := hseg4 (1 + k1) (1 + k2) (1 + k3) (1 + k4) hv1 hv2 hv3 hv4 (by omega)
      rw [hsum] at hcyc
      exact hno4 hcyc
    · by_cases c1 : h1 ≠ a1
      · exact Or.inl (hswitch_deg6 hh1 ha1 c1)
      · by_cases c2' : b2 ≠ c2
        · exact Or.inr (Or.inl (hswitch_deg6 hb2 hc2 c2'))
        · by_cases c3 : d3 ≠ e3
          · exact Or.inr (Or.inr (Or.inl (hswitch_deg6 hd3 he3 c3)))
          · by_cases c4 : f4 ≠ g4
            · exact Or.inr (Or.inr (Or.inr (hswitch_deg6 hf4 hg4 c4)))
            · push Not at c1 c2' c3 c4
              simp [k1, k2, k3, k4, c1, c2', c3, c4] at hD1
    · exfalso
      have hw1 : (h1 = a1 ∧ 1 + 2 * k1 = 1) ∨ (h1 ≠ a1 ∧ (1 + 2 * k1 = 2 ∨ 1 + 2 * k1 = 3)) := by
        by_cases h : h1 = a1 <;> simp [k1, h]
      have hw2 : (b2 = c2 ∧ 1 + 2 * k2 = 1) ∨ (b2 ≠ c2 ∧ (1 + 2 * k2 = 2 ∨ 1 + 2 * k2 = 3)) := by
        by_cases h : b2 = c2 <;> simp [k2, h]
      have hw3 : (d3 = e3 ∧ 1 + 2 * k3 = 1) ∨ (d3 ≠ e3 ∧ (1 + 2 * k3 = 2 ∨ 1 + 2 * k3 = 3)) := by
        by_cases h : d3 = e3 <;> simp [k3, h]
      have hw4 : (f4 = g4 ∧ 1 + 2 * k4 = 1) ∨ (f4 ≠ g4 ∧ (1 + 2 * k4 = 2 ∨ 1 + 2 * k4 = 3)) := by
        by_cases h : f4 = g4 <;> simp [k4, h]
      have hsum : (1 + 2 * k1) + (1 + 2 * k2) + (1 + 2 * k3) + (1 + 2 * k4) = 8 := by omega
      have hcyc := hseg4 (1 + 2 * k1) (1 + 2 * k2) (1 + 2 * k3) (1 + 2 * k4)
        hw1 hw2 hw3 hw4 (by omega)
      rw [hsum] at hcyc
      exact hno8 hcyc
    · exfalso
      by_cases h1eq : h1 = a1
      · have ne2 : b2 ≠ c2 := by intro h; simp [k1, k2, h1eq, h] at hD3; omega
        have ne3 : d3 ≠ e3 := by intro h; simp [k1, k3, h1eq, h] at hD3; omega
        have ne4 : f4 ≠ g4 := by intro h; simp [k1, k4, h1eq, h] at hD3; omega
        exact hno8 (hseg4 1 3 2 2 (Or.inl ⟨h1eq, rfl⟩) (Or.inr ⟨ne2, Or.inr rfl⟩)
          (Or.inr ⟨ne3, Or.inl rfl⟩) (Or.inr ⟨ne4, Or.inl rfl⟩) (by omega))
      · have hk1_eq : k1 = 1 := by simp [k1, h1eq]
        have hsum : 3 + (1 + k2) + (1 + k3) + (1 + k4) = 8 := by omega
        have hcyc := hseg4 3 (1 + k2) (1 + k3) (1 + k4)
          (Or.inr ⟨h1eq, Or.inr rfl⟩) hv2 hv3 hv4 (by omega)
        rw [hsum] at hcyc
        exact hno8 hcyc
    · exfalso
      have ne1 : h1 ≠ a1 := by intro h; simp [k1, h] at hD4; omega
      have ne2 : b2 ≠ c2 := by intro h; simp [k2, h] at hD4; omega
      have ne3 : d3 ≠ e3 := by intro h; simp [k3, h] at hD4; omega
      have ne4 : f4 ≠ g4 := by intro h; simp [k4, h] at hD4; omega
      exact hno8 (hseg4 2 2 2 2 (Or.inr ⟨ne1, Or.inl rfl⟩) (Or.inr ⟨ne2, Or.inl rfl⟩)
        (Or.inr ⟨ne3, Or.inl rfl⟩) (Or.inr ⟨ne4, Or.inl rfl⟩) (by omega))
  exact ⟨m, Q, inferInstance, q, hQ_conn, hQ_deg, hQ_has6, hQ_has4,
    hcard_eq, hfiber_iff_deg6, hfiber_iff_deg4, fun _ _ => Iff.rfl, hQ_tri_deg, hQ_c4_deg⟩
end W2MixedC5Quotient

namespace W2QuarticC5OrderH1Upgrade
open SimpleGraph Finset
private lemma card_filter_ep_le_two
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (i : Fin m) (u : W) :
    ((Q.neighborFinset i).filter fun j => ep i j = u).card ≤ 2 := by
  classical
  let S := (Q.neighborFinset i).filter fun j => ep i j = u
  have himg : S.image (fun j => ep j i) ⊆ U.neighborFinset u := by
    intro w hw
    obtain ⟨j, hjS, rfl⟩ := mem_image.mp hw
    obtain ⟨hjN, hje⟩ := mem_filter.mp hjS
    have hqij : Q.Adj i j := (Q.mem_neighborFinset i j).mp hjN
    have hadj := hep_adj i j hqij
    rw [hje] at hadj
    exact (U.mem_neighborFinset u _).mpr hadj
  have hinj : Set.InjOn (fun j => ep j i) (S : Set (Fin m)) := by
    intro j1 hj1 j2 hj2 heq
    have h1 : Q.Adj i j1 := (Q.mem_neighborFinset i j1).mp (mem_filter.mp hj1).1
    have h2 : Q.Adj i j2 := (Q.mem_neighborFinset i j2).mp (mem_filter.mp hj2).1
    have hq1 : q (ep j1 i) = j1 := hep_q j1 i h1.symm
    have hq2 : q (ep j2 i) = j2 := hep_q j2 i h2.symm
    dsimp only at heq
    rw [← hq1, ← hq2, heq]
  calc S.card = (S.image (fun j => ep j i)).card := (card_image_of_injOn hinj).symm
    _ ≤ (U.neighborFinset u).card := card_le_card himg
    _ = U.degree u := card_neighborFinset_eq_degree U u
    _ = 2 := hU_deg u
private lemma card_filter_ep_eq_two
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    {i : Fin m} {u : W} (hu : q u = i) :
    ((Q.neighborFinset i).filter fun j => ep i j = u).card = 2 := by
  classical
  let F : Finset W := univ.filter fun x : W => q x = i
  have hF_card : F.card = 3 := hfiber_card i
  have huF : u ∈ F := mem_filter.mpr ⟨mem_univ u, hu⟩
  have hsum_eq : ∑ x ∈ F, ((Q.neighborFinset i).filter fun j => ep i j = x).card = 6 := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (f := ep i) (s := Q.neighborFinset i) (t := F) (fun j hj => by
        exact mem_filter.mpr ⟨mem_univ _, hep_q i j ((Q.mem_neighborFinset i j).mp hj)⟩)
    rw [card_neighborFinset_eq_degree, hQ_deg i] at hf
    exact hf.symm
  have hle : ∀ x ∈ F, ((Q.neighborFinset i).filter fun j => ep i j = x).card ≤ 2 :=
    fun x _ => card_filter_ep_le_two U Q q hU_deg ep hep_q hep_adj i x
  have hsum_erase : ∑ x ∈ F.erase u, ((Q.neighborFinset i).filter fun j => ep i j = x).card ≤ 4 := by
    calc ∑ x ∈ F.erase u, ((Q.neighborFinset i).filter fun j => ep i j = x).card
        ≤ ∑ _x ∈ F.erase u, 2 := sum_le_sum (fun x hx => hle x (mem_of_mem_erase hx))
      _ = (F.erase u).card * 2 := by rw [sum_const, smul_eq_mul]
      _ = 4 := by rw [card_erase_of_mem huF, hF_card]
  have hsplit := Finset.add_sum_erase F
    (fun x => ((Q.neighborFinset i).filter fun j => ep i j = x).card) huF
  have hu_le : ((Q.neighborFinset i).filter fun j => ep i j = u).card ≤ 2 := hle u huF
  omega
private lemma card_switch_nbrs_eq_four
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    {i p : Fin m} (hip : Q.Adj i p) :
    ((Q.neighborFinset i).filter fun j => ep i j ≠ ep i p).card = 4 := by
  classical
  have h2 := card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj (hep_q i p hip)
  have hadd : ((Q.neighborFinset i).filter fun j => ep i j = ep i p).card +
      ((Q.neighborFinset i).filter fun j => ep i j ≠ ep i p).card =
      (Q.neighborFinset i).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ Q.neighborFinset i,
        (if ep i j = ep i p then 1 else 0) + (if ep i j ≠ ep i p then 1 else 0) = 1 := by
      intro j _; by_cases h : ep i j = ep i p <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [card_neighborFinset_eq_degree, hQ_deg i] at hadd
  omega
private lemma ep_ne_of_two_other_nbrs
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    {i j1 j2 j3 : Fin m}
    (h1 : Q.Adj i j1) (h2 : Q.Adj i j2) (h3 : Q.Adj i j3)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (heq12 : ep i j1 = ep i j2) :
    ep i j3 ≠ ep i j1 := by
  classical
  intro heq31
  let S := (Q.neighborFinset i).filter fun j => ep i j = ep i j1
  have hsub : ({j1, j2, j3} : Finset (Fin m)) ⊆ S := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with h | h | h
    · rw [h]; exact mem_filter.mpr ⟨(Q.mem_neighborFinset i j1).mpr h1, rfl⟩
    · rw [h]; exact mem_filter.mpr ⟨(Q.mem_neighborFinset i j2).mpr h2, heq12.symm⟩
    · rw [h]; exact mem_filter.mpr ⟨(Q.mem_neighborFinset i j3).mpr h3, heq31⟩
  have hcard3 : ({j1, j2, j3} : Finset (Fin m)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
      card_singleton]
  have hle : S.card ≤ 2 := card_filter_ep_le_two U Q q hU_deg ep hep_q hep_adj i (ep i j1)
  have h3le := card_le_card hsub
  omega
private lemma exists_port_decomp_same
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    {i u1 u2 : Fin m} (hu1 : Q.Adj i u1) (hu2 : Q.Adj i u2) (h12 : u1 ≠ u2)
    (heq : ep i u1 = ep i u2) :
    ∃ p1a p1b p2a p2b : Fin m,
      (Q.neighborFinset i \ {u1, u2}) = {p1a, p1b, p2a, p2b} ∧
      ([p1a, p1b, p2a, p2b] : List (Fin m)).Nodup ∧
      ep i p1a = ep i p1b ∧ ep i p2a = ep i p2b ∧
      ep i p1a ≠ ep i p2a ∧ ep i p1a ≠ ep i u1 ∧ ep i p2a ≠ ep i u1 := by
  classical
  let F : Finset W := univ.filter fun x : W => q x = i
  have hF_card : F.card = 3 := hfiber_card i
  have hx0F : ep i u1 ∈ F := mem_filter.mpr ⟨mem_univ _, hep_q i u1 hu1⟩
  have hFer : (F.erase (ep i u1)).card = 2 := by rw [card_erase_of_mem hx0F, hF_card]
  obtain ⟨x1, x2, hx12, hFer_eq⟩ := Finset.card_eq_two.mp hFer
  have hx1_er : x1 ∈ F.erase (ep i u1) := by rw [hFer_eq]; simp
  have hx2_er : x2 ∈ F.erase (ep i u1) := by rw [hFer_eq]; simp
  have hx1_ne0 : x1 ≠ ep i u1 := (mem_erase.mp hx1_er).1
  have hx2_ne0 : x2 ≠ ep i u1 := (mem_erase.mp hx2_er).1
  have hqx1 : q x1 = i := (mem_filter.mp (mem_of_mem_erase hx1_er)).2
  have hqx2 : q x2 = i := (mem_filter.mp (mem_of_mem_erase hx2_er)).2
  have hc1 := card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj hqx1
  have hc2 := card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj hqx2
  have hc0 := card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj (hep_q i u1 hu1)
  obtain ⟨p1a, p1b, hp1_ne, hp1_eq⟩ := Finset.card_eq_two.mp hc1
  obtain ⟨p2a, p2b, hp2_ne, hp2_eq⟩ := Finset.card_eq_two.mp hc2
  have hmem_p1a : p1a ∈ (Q.neighborFinset i).filter fun j => ep i j = x1 := by rw [hp1_eq]; simp
  have hmem_p1b : p1b ∈ (Q.neighborFinset i).filter fun j => ep i j = x1 := by rw [hp1_eq]; simp
  have hmem_p2a : p2a ∈ (Q.neighborFinset i).filter fun j => ep i j = x2 := by rw [hp2_eq]; simp
  have hmem_p2b : p2b ∈ (Q.neighborFinset i).filter fun j => ep i j = x2 := by rw [hp2_eq]; simp
  have ep1a : ep i p1a = x1 := (mem_filter.mp hmem_p1a).2
  have ep1b : ep i p1b = x1 := (mem_filter.mp hmem_p1b).2
  have ep2a : ep i p2a = x2 := (mem_filter.mp hmem_p2a).2
  have ep2b : ep i p2b = x2 := (mem_filter.mp hmem_p2b).2
  have h0_eq : ((Q.neighborFinset i).filter fun j => ep i j = ep i u1) = {u1, u2} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc0, card_pair h12])).symm
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with hj | hj
    · rw [hj]; exact mem_filter.mpr ⟨(Q.mem_neighborFinset i u1).mpr hu1, rfl⟩
    · rw [hj]; exact mem_filter.mpr ⟨(Q.mem_neighborFinset i u2).mpr hu2, heq.symm⟩
  have hsdiff : (Q.neighborFinset i \ {u1, u2}) = {p1a, p1b, p2a, p2b} := by
    ext j
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hjN, hnot⟩
      have hjF : ep i j ∈ F := mem_filter.mpr ⟨mem_univ _, hep_q i j ((Q.mem_neighborFinset i j).mp hjN)⟩
      have hne0 : ep i j ≠ ep i u1 := by
        intro h0
        have hj0 : j ∈ ({u1, u2} : Finset (Fin m)) := by
          rw [← h0_eq]; exact mem_filter.mpr ⟨hjN, h0⟩
        simp only [mem_insert, mem_singleton] at hj0
        exact hnot hj0
      have hjer : ep i j ∈ F.erase (ep i u1) := mem_erase.mpr ⟨hne0, hjF⟩
      rw [hFer_eq, mem_insert, mem_singleton] at hjer
      rcases hjer with h1 | h2
      · have : j ∈ ({p1a, p1b} : Finset (Fin m)) := by rw [← hp1_eq]; exact mem_filter.mpr ⟨hjN, h1⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have : j ∈ ({p2a, p2b} : Finset (Fin m)) := by rw [← hp2_eq]; exact mem_filter.mpr ⟨hjN, h2⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨(mem_filter.mp hmem_p1a).1, fun h => ?_⟩
        rcases h with rfl | rfl
        · exact hx1_ne0 ep1a.symm
        · exact hx1_ne0 (ep1a.symm.trans heq.symm)
      · refine ⟨(mem_filter.mp hmem_p1b).1, fun h => ?_⟩
        rcases h with rfl | rfl
        · exact hx1_ne0 ep1b.symm
        · exact hx1_ne0 (ep1b.symm.trans heq.symm)
      · refine ⟨(mem_filter.mp hmem_p2a).1, fun h => ?_⟩
        rcases h with rfl | rfl
        · exact hx2_ne0 ep2a.symm
        · exact hx2_ne0 (ep2a.symm.trans heq.symm)
      · refine ⟨(mem_filter.mp hmem_p2b).1, fun h => ?_⟩
        rcases h with rfl | rfl
        · exact hx2_ne0 ep2b.symm
        · exact hx2_ne0 (ep2b.symm.trans heq.symm)
  have hnd : ([p1a, p1b, p2a, p2b] : List (Fin m)).Nodup := by
    have h1a2a : p1a ≠ p2a := fun h => hx12 (ep1a.symm.trans (h ▸ ep2a))
    have h1a2b : p1a ≠ p2b := fun h => hx12 (ep1a.symm.trans (h ▸ ep2b))
    have h1b2a : p1b ≠ p2a := fun h => hx12 (ep1b.symm.trans (h ▸ ep2a))
    have h1b2b : p1b ≠ p2b := fun h => hx12 (ep1b.symm.trans (h ▸ ep2b))
    simp [hp1_ne, hp2_ne, h1a2a, h1a2b, h1b2a, h1b2b]
  refine ⟨p1a, p1b, p2a, p2b, hsdiff, hnd, ep1a.trans ep1b.symm, ep2a.trans ep2b.symm, ?_, ?_, ?_⟩
  · rw [ep1a, ep2a]; exact hx12
  · rw [ep1a]; exact hx1_ne0
  · rw [ep2a]; exact hx2_ne0
private lemma exists_port_decomp_diff
    {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    {i u0 u1 : Fin m} (hu0 : Q.Adj i u0) (hu1 : Q.Adj i u1)
    (hne : ep i u0 ≠ ep i u1) :
    ∃ b0 b1 b2 b3 : Fin m,
      (Q.neighborFinset i \ {u0, u1}) = {b0, b1, b2, b3} ∧
      ([b0, b1, b2, b3] : List (Fin m)).Nodup ∧
      ep i b0 = ep i u0 ∧ ep i b1 = ep i u1 ∧
      ep i b2 = ep i b3 ∧ ep i b2 ≠ ep i u0 ∧ ep i b2 ≠ ep i u1 := by
  classical
  let F : Finset W := univ.filter fun x : W => q x = i
  have hF_card : F.card = 3 := hfiber_card i
  have hx0F : ep i u0 ∈ F := mem_filter.mpr ⟨mem_univ _, hep_q i u0 hu0⟩
  have hx1F : ep i u1 ∈ F := mem_filter.mpr ⟨mem_univ _, hep_q i u1 hu1⟩
  have hsubF : ({ep i u0, ep i u1} : Finset W) ⊆ F := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hFrem : (F \ {ep i u0, ep i u1}).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hsubF, hF_card, card_pair hne]
  obtain ⟨x2, hx2_eq⟩ := Finset.card_eq_one.mp hFrem
  have hx2_mem : x2 ∈ F \ {ep i u0, ep i u1} := by rw [hx2_eq]; exact mem_singleton_self x2
  have hqx2 : q x2 = i := (mem_filter.mp (mem_sdiff.mp hx2_mem).1).2
  have hx2_ne0 : x2 ≠ ep i u0 := fun h => (mem_sdiff.mp hx2_mem).2 (by simp [h])
  have hx2_ne1 : x2 ≠ ep i u1 := fun h => (mem_sdiff.mp hx2_mem).2 (by simp [h])
  let P0 := (Q.neighborFinset i).filter fun j => ep i j = ep i u0
  let P1 := (Q.neighborFinset i).filter fun j => ep i j = ep i u1
  let P2 := (Q.neighborFinset i).filter fun j => ep i j = x2
  have hP0_card : P0.card = 2 :=
    card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj (hep_q i u0 hu0)
  have hP1_card : P1.card = 2 :=
    card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj (hep_q i u1 hu1)
  have hP2_card : P2.card = 2 :=
    card_filter_ep_eq_two U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj hqx2
  have hu0P0 : u0 ∈ P0 := mem_filter.mpr ⟨(Q.mem_neighborFinset i u0).mpr hu0, rfl⟩
  have hu1P1 : u1 ∈ P1 := mem_filter.mpr ⟨(Q.mem_neighborFinset i u1).mpr hu1, rfl⟩
  obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp (show (P0.erase u0).card = 1 by
    rw [card_erase_of_mem hu0P0, hP0_card])
  obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp (show (P1.erase u1).card = 1 by
    rw [card_erase_of_mem hu1P1, hP1_card])
  obtain ⟨b2, b3, hb23, hP2_eq⟩ := Finset.card_eq_two.mp hP2_card
  have hb0_er : b0 ∈ P0.erase u0 := by rw [hb0_eq]; exact mem_singleton_self b0
  have hb1_er : b1 ∈ P1.erase u1 := by rw [hb1_eq]; exact mem_singleton_self b1
  have hb0_ne_u0 : b0 ≠ u0 := (mem_erase.mp hb0_er).1
  have hb1_ne_u1 : b1 ≠ u1 := (mem_erase.mp hb1_er).1
  have hb0P0 : b0 ∈ P0 := mem_of_mem_erase hb0_er
  have hb1P1 : b1 ∈ P1 := mem_of_mem_erase hb1_er
  have hb2P2 : b2 ∈ P2 := by rw [hP2_eq]; simp
  have hb3P2 : b3 ∈ P2 := by rw [hP2_eq]; simp
  have ep_b0 : ep i b0 = ep i u0 := (mem_filter.mp hb0P0).2
  have ep_b1 : ep i b1 = ep i u1 := (mem_filter.mp hb1P1).2
  have ep_b2 : ep i b2 = x2 := (mem_filter.mp hb2P2).2
  have ep_b3 : ep i b3 = x2 := (mem_filter.mp hb3P2).2
  have hsdiff : (Q.neighborFinset i \ {u0, u1}) = {b0, b1, b2, b3} := by
    ext j
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hjN, hnot⟩
      have hju0 : j ≠ u0 := fun h => hnot (Or.inl h)
      have hju1 : j ≠ u1 := fun h => hnot (Or.inr h)
      have hjF : ep i j ∈ F := mem_filter.mpr ⟨mem_univ _, hep_q i j ((Q.mem_neighborFinset i j).mp hjN)⟩
      by_cases h0 : ep i j = ep i u0
      · have : j ∈ P0.erase u0 := mem_erase.mpr ⟨hju0, mem_filter.mpr ⟨hjN, h0⟩⟩
        rw [hb0_eq, mem_singleton] at this
        exact Or.inl this
      · by_cases h1 : ep i j = ep i u1
        · have : j ∈ P1.erase u1 := mem_erase.mpr ⟨hju1, mem_filter.mpr ⟨hjN, h1⟩⟩
          rw [hb1_eq, mem_singleton] at this
          exact Or.inr (Or.inl this)
        · have : ep i j ∈ F \ {ep i u0, ep i u1} := mem_sdiff.mpr ⟨hjF, by simp [h0, h1]⟩
          rw [hx2_eq, mem_singleton] at this
          have hjP2 : j ∈ P2 := mem_filter.mpr ⟨hjN, this⟩
          rw [hP2_eq, mem_insert, mem_singleton] at hjP2
          rcases hjP2 with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(mem_filter.mp hb0P0).1, by rintro (h | h); exact hb0_ne_u0 h; exact hne (ep_b0.symm.trans (congrArg (ep i) h))⟩
      · exact ⟨(mem_filter.mp hb1P1).1, by rintro (h | h); exact hne ((congrArg (ep i) h).symm.trans ep_b1); exact hb1_ne_u1 h⟩
      · exact ⟨(mem_filter.mp hb2P2).1, by rintro (h | h); exact hx2_ne0 (ep_b2.symm.trans (congrArg (ep i) h)); exact hx2_ne1 (ep_b2.symm.trans (congrArg (ep i) h))⟩
      · exact ⟨(mem_filter.mp hb3P2).1, by rintro (h | h); exact hx2_ne0 (ep_b3.symm.trans (congrArg (ep i) h)); exact hx2_ne1 (ep_b3.symm.trans (congrArg (ep i) h))⟩
  have hnd : ([b0, b1, b2, b3] : List (Fin m)).Nodup := by
    have h01 : b0 ≠ b1 := fun h => hne (ep_b0.symm.trans (h ▸ ep_b1))
    have h02 : b0 ≠ b2 := fun h => hx2_ne0 (ep_b2.symm.trans (h ▸ ep_b0))
    have h03 : b0 ≠ b3 := fun h => hx2_ne0 (ep_b3.symm.trans (h ▸ ep_b0))
    have h12 : b1 ≠ b2 := fun h => hx2_ne1 (ep_b2.symm.trans (h ▸ ep_b1))
    have h13 : b1 ≠ b3 := fun h => hx2_ne1 (ep_b3.symm.trans (h ▸ ep_b1))
    simp [h01, h02, h03, h12, h13, hb23]
  refine ⟨b0, b1, b2, b3, hsdiff, hnd, ep_b0, ep_b1, ep_b2.trans ep_b3.symm, ?_, ?_⟩
  · rw [ep_b2]; exact hx2_ne0
  · rw [ep_b2]; exact hx2_ne1
private lemma switch_c3_ep
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {i0 i1 i2 : Fin m}
    (e01 : Q.Adj i0 i1) (e12 : Q.Adj i1 i2) (e20 : Q.Adj i2 i0) :
    (if ep i0 i2 ≠ ep i0 i1 then 1 else 0) +
    (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
    (if ep i2 i1 ≠ ep i2 i0 then 1 else 0) = 2 := by
  classical
  have h01 : i0 ≠ i1 := Q.ne_of_adj e01
  have h12 : i1 ≠ i2 := Q.ne_of_adj e12
  have h20 : i2 ≠ i0 := Q.ne_of_adj e20
  let f : Fin 3 → Fin m := ![i0, i1, i2]
  have hfi : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact (h01 hab).elim
    · exact (h20 hab.symm).elim
    · exact (h01 hab.symm).elim
    · exact (h12 hab).elim
    · exact (h20 hab).elim
    · exact (h12 hab.symm).elim
  let x : Fin 3 → W := ![ep i0 i2, ep i1 i0, ep i2 i1]
  let y : Fin 3 → W := ![ep i0 i1, ep i1 i2, ep i2 i0]
  have hqx : ∀ k : Fin 3, q (x k) = f k := by
    intro k; fin_cases k <;> simp [x, f]
    · exact hep_q i0 i2 e20.symm
    · exact hep_q i1 i0 e01.symm
    · exact hep_q i2 i1 e12.symm
  have hqy : ∀ k : Fin 3, q (y k) = f k := by
    intro k; fin_cases k <;> simp [y, f]
    · exact hep_q i0 i1 e01
    · exact hep_q i1 i2 e12
    · exact hep_q i2 i0 e20
  have hnext : ∀ k : Fin 3, H.Adj (y k) (x ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
    intro k; fin_cases k <;> simp [x, y]
    · exact hH_of_U _ _ (hep_adj i0 i1 e01)
    · exact hH_of_U _ _ (hep_adj i1 i2 e12)
    · exact hH_of_U _ _ (hep_adj i2 i0 e20)
  have hs := (hswitch 3 (by decide) f hfi x y hqx hqy hnext).1 rfl
  have hsum : (univ.filter (fun k : Fin 3 => x k ≠ y k)).card =
      (if ep i0 i2 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    rfl
  omega
private lemma switch_c4_ep
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {i0 i1 i2 i3 : Fin m}
    (e01 : Q.Adj i0 i1) (e12 : Q.Adj i1 i2) (e23 : Q.Adj i2 i3) (e30 : Q.Adj i3 i0)
    (h02 : i0 ≠ i2) (h13 : i1 ≠ i3) :
    (if ep i0 i3 ≠ ep i0 i1 then 1 else 0) +
    (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
    (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
    (if ep i3 i2 ≠ ep i3 i0 then 1 else 0) = 1 := by
  classical
  have h01 : i0 ≠ i1 := Q.ne_of_adj e01
  have h12 : i1 ≠ i2 := Q.ne_of_adj e12
  have h23 : i2 ≠ i3 := Q.ne_of_adj e23
  have h30 : i3 ≠ i0 := Q.ne_of_adj e30
  let f : Fin 4 → Fin m := ![i0, i1, i2, i3]
  have hfi : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact (h01 hab).elim
    · exact (h02 hab).elim
    · exact (h30 hab.symm).elim
    · exact (h01 hab.symm).elim
    · exact (h12 hab).elim
    · exact (h13 hab).elim
    · exact (h02 hab.symm).elim
    · exact (h12 hab.symm).elim
    · exact (h23 hab).elim
    · exact (h30 hab).elim
    · exact (h13 hab.symm).elim
    · exact (h23 hab.symm).elim
  let x : Fin 4 → W := ![ep i0 i3, ep i1 i0, ep i2 i1, ep i3 i2]
  let y : Fin 4 → W := ![ep i0 i1, ep i1 i2, ep i2 i3, ep i3 i0]
  have hqx : ∀ k : Fin 4, q (x k) = f k := by
    intro k; fin_cases k <;> simp [x, f]
    · exact hep_q i0 i3 e30.symm
    · exact hep_q i1 i0 e01.symm
    · exact hep_q i2 i1 e12.symm
    · exact hep_q i3 i2 e23.symm
  have hqy : ∀ k : Fin 4, q (y k) = f k := by
    intro k; fin_cases k <;> simp [y, f]
    · exact hep_q i0 i1 e01
    · exact hep_q i1 i2 e12
    · exact hep_q i2 i3 e23
    · exact hep_q i3 i0 e30
  have hnext : ∀ k : Fin 4, H.Adj (y k) (x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
    intro k; fin_cases k <;> simp [x, y]
    · exact hH_of_U _ _ (hep_adj i0 i1 e01)
    · exact hH_of_U _ _ (hep_adj i1 i2 e12)
    · exact hH_of_U _ _ (hep_adj i2 i3 e23)
    · exact hH_of_U _ _ (hep_adj i3 i0 e30)
  have hs := (hswitch 4 (by decide) f hfi x y hqx hqy hnext).2.1 rfl
  have hsum : (univ.filter (fun k : Fin 4 => x k ≠ y k)).card =
      (if ep i0 i3 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    rfl
  omega
private lemma switch_c5_ep
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {i0 i1 i2 i3 i4 : Fin m}
    (e01 : Q.Adj i0 i1) (e12 : Q.Adj i1 i2) (e23 : Q.Adj i2 i3)
    (e34 : Q.Adj i3 i4) (e40 : Q.Adj i4 i0)
    (hnd : ([i0, i1, i2, i3, i4] : List (Fin m)).Nodup) :
    ((if ep i0 i4 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i0 then 1 else 0)) ≠ 2 ∧
    ((if ep i0 i4 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i0 then 1 else 0)) ≠ 3 := by
  classical
  let f : Fin 5 → Fin m := ![i0, i1, i2, i3, i4]
  have hfi : Function.Injective f := by
    have hget : ∀ a : Fin 5, f a = [i0, i1, i2, i3, i4][a.val] := by
      intro a; fin_cases a <;> rfl
    intro a b hab
    rw [hget a, hget b] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let x : Fin 5 → W := ![ep i0 i4, ep i1 i0, ep i2 i1, ep i3 i2, ep i4 i3]
  let y : Fin 5 → W := ![ep i0 i1, ep i1 i2, ep i2 i3, ep i3 i4, ep i4 i0]
  have hqx : ∀ k : Fin 5, q (x k) = f k := by
    intro k; fin_cases k <;> simp [x, f]
    · exact hep_q i0 i4 e40.symm
    · exact hep_q i1 i0 e01.symm
    · exact hep_q i2 i1 e12.symm
    · exact hep_q i3 i2 e23.symm
    · exact hep_q i4 i3 e34.symm
  have hqy : ∀ k : Fin 5, q (y k) = f k := by
    intro k; fin_cases k <;> simp [y, f]
    · exact hep_q i0 i1 e01
    · exact hep_q i1 i2 e12
    · exact hep_q i2 i3 e23
    · exact hep_q i3 i4 e34
    · exact hep_q i4 i0 e40
  have hnext : ∀ k : Fin 5, H.Adj (y k) (x ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
    intro k; fin_cases k <;> simp [x, y]
    · exact hH_of_U _ _ (hep_adj i0 i1 e01)
    · exact hH_of_U _ _ (hep_adj i1 i2 e12)
    · exact hH_of_U _ _ (hep_adj i2 i3 e23)
    · exact hH_of_U _ _ (hep_adj i3 i4 e34)
    · exact hH_of_U _ _ (hep_adj i4 i0 e40)
  have hs := (hswitch 5 (by decide) f hfi x y hqx hqy hnext).2.2.1 rfl
  have hsum : (univ.filter (fun k : Fin 5 => x k ≠ y k)).card =
      (if ep i0 i4 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    rfl
  omega
private lemma switch_c6_ep
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {i0 i1 i2 i3 i4 i5 : Fin m}
    (e01 : Q.Adj i0 i1) (e12 : Q.Adj i1 i2) (e23 : Q.Adj i2 i3)
    (e34 : Q.Adj i3 i4) (e45 : Q.Adj i4 i5) (e50 : Q.Adj i5 i0)
    (hnd : ([i0, i1, i2, i3, i4, i5] : List (Fin m)).Nodup) :
    ((if ep i0 i5 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i5 then 1 else 0) +
      (if ep i5 i4 ≠ ep i5 i0 then 1 else 0)) ≤ 4 := by
  classical
  let f : Fin 6 → Fin m := ![i0, i1, i2, i3, i4, i5]
  have hfi : Function.Injective f := by
    have hget : ∀ a : Fin 6, f a = [i0, i1, i2, i3, i4, i5][a.val] := by
      intro a; fin_cases a <;> rfl
    intro a b hab
    rw [hget a, hget b] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let x : Fin 6 → W := ![ep i0 i5, ep i1 i0, ep i2 i1, ep i3 i2, ep i4 i3, ep i5 i4]
  let y : Fin 6 → W := ![ep i0 i1, ep i1 i2, ep i2 i3, ep i3 i4, ep i4 i5, ep i5 i0]
  have hqx : ∀ k : Fin 6, q (x k) = f k := by
    intro k; fin_cases k <;> simp [x, f]
    · exact hep_q i0 i5 e50.symm
    · exact hep_q i1 i0 e01.symm
    · exact hep_q i2 i1 e12.symm
    · exact hep_q i3 i2 e23.symm
    · exact hep_q i4 i3 e34.symm
    · exact hep_q i5 i4 e45.symm
  have hqy : ∀ k : Fin 6, q (y k) = f k := by
    intro k; fin_cases k <;> simp [y, f]
    · exact hep_q i0 i1 e01
    · exact hep_q i1 i2 e12
    · exact hep_q i2 i3 e23
    · exact hep_q i3 i4 e34
    · exact hep_q i4 i5 e45
    · exact hep_q i5 i0 e50
  have hnext : ∀ k : Fin 6, H.Adj (y k) (x ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
    intro k; fin_cases k <;> simp [x, y]
    · exact hH_of_U _ _ (hep_adj i0 i1 e01)
    · exact hH_of_U _ _ (hep_adj i1 i2 e12)
    · exact hH_of_U _ _ (hep_adj i2 i3 e23)
    · exact hH_of_U _ _ (hep_adj i3 i4 e34)
    · exact hH_of_U _ _ (hep_adj i4 i5 e45)
    · exact hH_of_U _ _ (hep_adj i5 i0 e50)
  have hs := (hswitch 6 (by decide) f hfi x y hqx hqy hnext).2.2.2.1 rfl
  have hsum : (univ.filter (fun k : Fin 6 => x k ≠ y k)).card =
      (if ep i0 i5 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i5 then 1 else 0) +
      (if ep i5 i4 ≠ ep i5 i0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_six]
    rfl
  omega
private lemma switch_c7_ep
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {i0 i1 i2 i3 i4 i5 i6 : Fin m}
    (e01 : Q.Adj i0 i1) (e12 : Q.Adj i1 i2) (e23 : Q.Adj i2 i3)
    (e34 : Q.Adj i3 i4) (e45 : Q.Adj i4 i5) (e56 : Q.Adj i5 i6) (e60 : Q.Adj i6 i0)
    (hnd : ([i0, i1, i2, i3, i4, i5, i6] : List (Fin m)).Nodup) :
    ((if ep i0 i6 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i5 then 1 else 0) +
      (if ep i5 i4 ≠ ep i5 i6 then 1 else 0) +
      (if ep i6 i5 ≠ ep i6 i0 then 1 else 0)) ≤ 4 := by
  classical
  let f : Fin 7 → Fin m := ![i0, i1, i2, i3, i4, i5, i6]
  have hfi : Function.Injective f := by
    have hget : ∀ a : Fin 7, f a = [i0, i1, i2, i3, i4, i5, i6][a.val] := by
      intro a; fin_cases a <;> rfl
    intro a b hab
    rw [hget a, hget b] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let x : Fin 7 → W := ![ep i0 i6, ep i1 i0, ep i2 i1, ep i3 i2, ep i4 i3, ep i5 i4, ep i6 i5]
  let y : Fin 7 → W := ![ep i0 i1, ep i1 i2, ep i2 i3, ep i3 i4, ep i4 i5, ep i5 i6, ep i6 i0]
  have hqx : ∀ k : Fin 7, q (x k) = f k := by
    intro k; fin_cases k <;> simp [x, f]
    · exact hep_q i0 i6 e60.symm
    · exact hep_q i1 i0 e01.symm
    · exact hep_q i2 i1 e12.symm
    · exact hep_q i3 i2 e23.symm
    · exact hep_q i4 i3 e34.symm
    · exact hep_q i5 i4 e45.symm
    · exact hep_q i6 i5 e56.symm
  have hqy : ∀ k : Fin 7, q (y k) = f k := by
    intro k; fin_cases k <;> simp [y, f]
    · exact hep_q i0 i1 e01
    · exact hep_q i1 i2 e12
    · exact hep_q i2 i3 e23
    · exact hep_q i3 i4 e34
    · exact hep_q i4 i5 e45
    · exact hep_q i5 i6 e56
    · exact hep_q i6 i0 e60
  have hnext : ∀ k : Fin 7, H.Adj (y k) (x ⟨(k.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
    intro k; fin_cases k <;> simp [x, y]
    · exact hH_of_U _ _ (hep_adj i0 i1 e01)
    · exact hH_of_U _ _ (hep_adj i1 i2 e12)
    · exact hH_of_U _ _ (hep_adj i2 i3 e23)
    · exact hH_of_U _ _ (hep_adj i3 i4 e34)
    · exact hH_of_U _ _ (hep_adj i4 i5 e45)
    · exact hH_of_U _ _ (hep_adj i5 i6 e56)
    · exact hH_of_U _ _ (hep_adj i6 i0 e60)
  have hs := (hswitch 7 (by decide) f hfi x y hqx hqy hnext).2.2.2.2 rfl
  have hsum : (univ.filter (fun k : Fin 7 => x k ≠ y k)).card =
      (if ep i0 i6 ≠ ep i0 i1 then 1 else 0) +
      (if ep i1 i0 ≠ ep i1 i2 then 1 else 0) +
      (if ep i2 i1 ≠ ep i2 i3 then 1 else 0) +
      (if ep i3 i2 ≠ ep i3 i4 then 1 else 0) +
      (if ep i4 i3 ≠ ep i4 i5 then 1 else 0) +
      (if ep i5 i4 ≠ ep i5 i6 then 1 else 0) +
      (if ep i6 i5 ≠ ep i6 i0 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_seven]
    rfl
  omega
private lemma c6_ns_ge_two
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    (f : Fin 6 → Fin m) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin 6, Q.Adj (f i) (f (i + 1))) :
    2 ≤ (univ.filter fun i : Fin 6 => ep (f i) (f (i + 5)) = ep (f i) (f (i + 1))).card := by
  classical
  let x : Fin 6 → W := fun i => ep (f i) (f (i + 5))
  let y : Fin 6 → W := fun i => ep (f i) (f (i + 1))
  have hqx : ∀ i : Fin 6, q (x i) = f i := by
    intro i
    have hprev : Q.Adj (f (i + 5)) (f i) := by
      have h := hf_adj (i + 5)
      have heq : (i + 5 : Fin 6) + 1 = i := by fin_cases i <;> decide
      rwa [heq] at h
    exact hep_q (f i) (f (i + 5)) hprev.symm
  have hqy : ∀ i : Fin 6, q (y i) = f i := fun i => hep_q (f i) (f (i + 1)) (hf_adj i)
  have hnext : ∀ i : Fin 6, H.Adj (y i) (x ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    have h1 : (⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i + 1 := by
      fin_cases i <;> decide
    have h2 : (i + 1 : Fin 6) + 5 = i := by fin_cases i <;> decide
    dsimp only [x, y]
    rw [h1, h2]
    exact hH_of_U _ _ (hep_adj (f i) (f (i + 1)) (hf_adj i))
  have hs := (hswitch 6 (by decide) f hf_inj x y hqx hqy hnext).2.2.2.1 rfl
  have hadd : (univ.filter fun i : Fin 6 => x i = y i).card +
      (univ.filter fun i : Fin 6 => x i ≠ y i).card = 6 := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ (univ : Finset (Fin 6)),
        (if x i = y i then 1 else 0) + (if x i ≠ y i then 1 else 0) = 1 := by
      intro i _; by_cases h : x i = y i <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  change (univ.filter fun i : Fin 6 => x i = y i).card ≥ 2
  omega
private lemma same_port_edge_isolation
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {w u v z : Fin m}
    (hwu : Q.Adj w u) (hwv : Q.Adj w v) (huv : Q.Adj u v)
    (hsame : ep w u = ep w v)
    (hwz : Q.Adj w z) (hzu : z ≠ u) (hzv : z ≠ v) :
    ¬ Q.Adj u z := by
  intro huz
  have huv_ne : u ≠ v := Q.ne_of_adj huv
  have hwu_ne : w ≠ u := Q.ne_of_adj hwu
  have hne_wz : ep w z ≠ ep w u :=
    ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj hwu hwv hwz huv_ne hzu.symm hzv.symm hsame
  have hne_wzv : ep w z ≠ ep w v := by rwa [← hsame]
  have hc3 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch hwu huv hwv.symm
  rw [if_neg (not_not.mpr hsame.symm)] at hc3
  have hsw_v : ep v w ≠ ep v u := by
    intro heq
    rw [if_neg (not_not.mpr heq.symm)] at hc3
    split_ifs at hc3 <;> omega
  have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
    hwv huv.symm huz hwz.symm hwu_ne hzv.symm
  rw [if_pos hne_wzv, if_pos hsw_v] at hc4
  omega
private lemma no_common_nbr_of_same_port_c3_and_other_nbr
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {t0 u1 u2 v1 w : Fin m}
    (e1 : Q.Adj t0 u1) (e2 : Q.Adj t0 u2) (e12 : Q.Adj u1 u2)
    (hsame : ep t0 u1 = ep t0 u2)
    (ev1 : Q.Adj t0 v1) (hv1u1 : v1 ≠ u1) (hv1u2 : v1 ≠ u2)
    (eu1w : Q.Adj u1 w) (ev1w : Q.Adj v1 w)
    (hwt0 : w ≠ t0) (hwu2 : w ≠ u2) :
    False := by
  have hu12 : u1 ≠ u2 := Q.ne_of_adj e12
  have hne_v1 : ep t0 v1 ≠ ep t0 u1 :=
    ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj e1 e2 ev1 hu12 hv1u1.symm hv1u2.symm hsame
  have hne_v1u2 : ep t0 v1 ≠ ep t0 u2 := by rwa [← hsame]
  have hc3 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch e1 e12 e2.symm
  rw [if_neg (not_not.mpr hsame.symm)] at hc3
  have hsw_u1 : ep u1 t0 ≠ ep u1 u2 := by
    intro h; rw [if_neg (not_not.mpr h)] at hc3; split_ifs at hc3 <;> omega
  have hsw_u2 : ep u2 u1 ≠ ep u2 t0 := by
    intro h; rw [if_neg (not_not.mpr h), if_pos hsw_u1] at hc3; omega
  have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
    e1 eu1w ev1w.symm ev1.symm hwt0.symm hv1u1.symm
  rw [if_pos hne_v1] at hc4
  have hns_u1 : ep u1 t0 = ep u1 w := by by_contra h; rw [if_pos h] at hc4; omega
  have hns_w : ep w u1 = ep w v1 := by by_contra h; rw [if_pos h] at hc4; omega
  have hns_v1 : ep v1 w = ep v1 t0 := by by_contra h; rw [if_pos h] at hc4; omega
  have hnd : ([t0, u2, u1, w, v1] : List (Fin m)).Nodup := by
    simp [Q.ne_of_adj e2, Q.ne_of_adj e1, hwt0.symm, Q.ne_of_adj ev1,
      hu12.symm, hwu2.symm, hv1u2.symm, Q.ne_of_adj eu1w, hv1u1.symm, (Q.ne_of_adj ev1w).symm]
  have hc5 := switch_c5_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
    e2 e12.symm eu1w ev1w.symm ev1.symm hnd
  have hsw_u1' : ep u1 u2 ≠ ep u1 w := by rw [← hns_u1]; exact hsw_u1.symm
  have hsw_u2' : ep u2 t0 ≠ ep u2 u1 := hsw_u2.symm
  rw [if_pos hne_v1u2, if_pos hsw_u2', if_pos hsw_u1', if_neg (not_not.mpr hns_w),
    if_neg (not_not.mpr hns_v1)] at hc5
  omega
private lemma switch_nbrs_disjoint
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {v a1 a2 : Fin m} (h1 : Q.Adj v a1) (h2 : Q.Adj v a2) (hne : a1 ≠ a2) :
    Disjoint
      ((Q.neighborFinset a1).filter fun w => ep a1 w ≠ ep a1 v)
      ((Q.neighborFinset a2).filter fun w => ep a2 w ≠ ep a2 v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have ha1w : Q.Adj a1 w := (Q.mem_neighborFinset a1 w).mp (mem_filter.mp hw1).1
  have hsw1 : ep a1 w ≠ ep a1 v := (mem_filter.mp hw1).2
  have ha2w : Q.Adj a2 w := (Q.mem_neighborFinset a2 w).mp (mem_filter.mp hw2).1
  have hsw2 : ep a2 w ≠ ep a2 v := (mem_filter.mp hw2).2
  have hvw : v ≠ w := fun h => hsw1 (by rw [h])
  have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
    h1 ha1w ha2w.symm h2.symm hvw hne
  have h1' : ep a1 v ≠ ep a1 w := hsw1.symm
  split_ifs at hc4 <;> omega
private lemma switch_pair_sum_eq_adj
    {W : Type*} [DecidableEq W]
    (H U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {w u v : Fin m} (hwu : Q.Adj w u) (hwv : Q.Adj w v) (hne : ep w u ≠ ep w v) :
    (if v ∈ (Q.neighborFinset u).filter (fun z => ep u z ≠ ep u w) then 1 else 0) +
    (if u ∈ (Q.neighborFinset v).filter (fun z => ep v z ≠ ep v w) then 1 else 0) =
    if Q.Adj u v then 1 else 0 := by
  classical
  by_cases huv : Q.Adj u v
  · rw [if_pos huv]
    have hc3 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch hwu huv hwv.symm
    have h1 : (v ∈ (Q.neighborFinset u).filter (fun z => ep u z ≠ ep u w)) ↔ ep u w ≠ ep u v := by
      simp [Q.mem_neighborFinset, huv, ne_comm]
    have h2 : (u ∈ (Q.neighborFinset v).filter (fun z => ep v z ≠ ep v w)) ↔ ep v u ≠ ep v w := by
      simp [Q.mem_neighborFinset, huv.symm]
    rw [if_pos hne.symm] at hc3
    simp only [h1, h2]
    omega
  · rw [if_neg huv]
    have h1 : v ∉ (Q.neighborFinset u).filter (fun z => ep u z ≠ ep u w) := by
      simp [Q.mem_neighborFinset, huv]
    have h2 : u ∉ (Q.neighborFinset v).filter (fun z => ep v z ≠ ep v w) := by
      simp [Q.mem_neighborFinset, Q.adj_comm, huv]
    rw [if_neg h1, if_neg h2]
private lemma diamond_inter_card_le_one
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {t0 t1 t2 : Fin m}
    (e01 : Q.Adj t0 t1) (e02 : Q.Adj t0 t2) (e12 : Q.Adj t1 t2)
    (hns0 : ep t0 t1 = ep t0 t2) :
    let N1 := Q.neighborFinset t1 \ {t0, t2}
    let N2 := Q.neighborFinset t2 \ {t0, t1}
    (∀ x ∈ N1 ∩ N2,
      ep x t1 = ep x t2 ∧ ep t1 x ≠ ep t1 t2 ∧ ep t2 x ≠ ep t2 t1 ∧
      ((ep t1 x = ep t1 t0 ∧ ep t2 x ≠ ep t2 t0) ∨
       (ep t1 x ≠ ep t1 t0 ∧ ep t2 x = ep t2 t0))) ∧
    (N1 ∩ N2).card ≤ 1 := by
  classical
  intro N1 N2
  have hc3_0 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch e01 e12 e02.symm
  rw [if_neg (not_not.mpr hns0.symm)] at hc3_0
  have hsw1 : ep t1 t0 ≠ ep t1 t2 := by
    intro h; rw [if_neg (not_not.mpr h)] at hc3_0; split_ifs at hc3_0 <;> omega
  have hsw2 : ep t2 t1 ≠ ep t2 t0 := by
    intro h; rw [if_neg (not_not.mpr h), if_pos hsw1] at hc3_0; omega
  have hchar : ∀ x ∈ N1 ∩ N2,
      ep x t1 = ep x t2 ∧ ep t1 x ≠ ep t1 t2 ∧ ep t2 x ≠ ep t2 t1 ∧
      ((ep t1 x = ep t1 t0 ∧ ep t2 x ≠ ep t2 t0) ∨
       (ep t1 x ≠ ep t1 t0 ∧ ep t2 x = ep t2 t0)) := by
    intro x hx
    have hx1 := (mem_inter.mp hx).1
    have hx2 := (mem_inter.mp hx).2
    have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx1).1
    have e2x : Q.Adj t2 x := (Q.mem_neighborFinset t2 x).mp (mem_sdiff.mp hx2).1
    have hxt0 : x ≠ t0 := fun h => (mem_sdiff.mp hx1).2 (by simp [h])
    have hc3x := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch e1x e2x.symm e12.symm
    have hc4x := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e01 e1x e2x.symm e02.symm hxt0.symm (Q.ne_of_adj e12)
    have h0 : ep t0 t2 = ep t0 t1 := hns0.symm
    rw [if_neg (not_not.mpr h0)] at hc4x
    have h1_sum : (if ep t1 t2 ≠ ep t1 x then 1 else 0) + (if ep t1 t0 ≠ ep t1 x then 1 else 0) ≥ 1 := by
      by_contra hlt
      have h1a : ep t1 t2 = ep t1 x := by by_contra h; rw [if_pos h] at hlt; omega
      have h1b : ep t1 t0 = ep t1 x := by by_contra h; rw [if_pos h] at hlt; omega
      exact hsw1 (h1b.trans h1a.symm)
    have h2_sum : (if ep t2 x ≠ ep t2 t1 then 1 else 0) + (if ep t2 x ≠ ep t2 t0 then 1 else 0) ≥ 1 := by
      by_contra hlt
      have h2a : ep t2 x = ep t2 t1 := by by_contra h; rw [if_pos h] at hlt; omega
      have h2b : ep t2 x = ep t2 t0 := by by_contra h; rw [if_pos h] at hlt; omega
      exact hsw2 (h2a.symm.trans h2b)
    have hx_eq : ep x t1 = ep x t2 := by
      by_contra hne
      rw [if_pos hne] at hc3x hc4x
      omega
    rw [if_neg (not_not.mpr hx_eq)] at hc3x hc4x
    have h1_ne2 : ep t1 x ≠ ep t1 t2 := by
      intro h; rw [if_neg (not_not.mpr h.symm)] at hc3x; split_ifs at hc3x <;> omega
    have h2_ne1 : ep t2 x ≠ ep t2 t1 := by
      intro h; rw [if_neg (not_not.mpr h)] at hc3x; split_ifs at hc3x <;> omega
    refine ⟨hx_eq, h1_ne2, h2_ne1, ?_⟩
    by_cases h10 : ep t1 x = ep t1 t0
    · rw [if_neg (not_not.mpr h10.symm)] at hc4x
      left
      refine ⟨h10, fun h20 => ?_⟩
      rw [if_neg (not_not.mpr h20)] at hc4x
      omega
    · rw [if_pos (Ne.symm h10)] at hc4x
      right
      refine ⟨h10, ?_⟩
      by_contra h20
      rw [if_pos h20] at hc4x
      omega
  refine ⟨hchar, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hcx := hchar x hx
  have hcy := hchar y hy
  have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp (mem_inter.mp hx).1).1
  have e2x : Q.Adj t2 x := (Q.mem_neighborFinset t2 x).mp (mem_sdiff.mp (mem_inter.mp hx).2).1
  have e1y : Q.Adj t1 y := (Q.mem_neighborFinset t1 y).mp (mem_sdiff.mp (mem_inter.mp hy).1).1
  have e2y : Q.Adj t2 y := (Q.mem_neighborFinset t2 y).mp (mem_sdiff.mp (mem_inter.mp hy).2).1
  have hxt0 : x ≠ t0 := fun h => (mem_sdiff.mp (mem_inter.mp hx).1).2 (by simp [h])
  have hyt0 : y ≠ t0 := fun h => (mem_sdiff.mp (mem_inter.mp hy).1).2 (by simp [h])
  have hc4xy := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
    e1x e2x.symm e2y e1y.symm (Q.ne_of_adj e12) hxy
  rw [if_neg (not_not.mpr hcx.1), if_neg (not_not.mpr hcy.1.symm)] at hc4xy
  by_cases h1xy : ep t1 y = ep t1 x
  · have hx1_ne : ep t1 x ≠ ep t1 t0 := by
      intro h10
      exact ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
        e1x e1y e01.symm hxy hxt0 hyt0 h1xy.symm h10.symm
    have hy1_ne : ep t1 y ≠ ep t1 t0 := h1xy.symm ▸ hx1_ne
    have hx2_eq : ep t2 x = ep t2 t0 := by
      rcases hcx.2.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hx1_ne h).elim
      · exact h
    have hy2_eq : ep t2 y = ep t2 t0 := by
      rcases hcy.2.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hy1_ne h).elim
      · exact h
    exact ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e2x e2y e02.symm hxy hxt0 hyt0 (hx2_eq.trans hy2_eq.symm) hx2_eq.symm
  · have h2xy : ep t2 x = ep t2 y := by
      rw [if_pos h1xy] at hc4xy
      by_contra hne
      rw [if_pos hne] at hc4xy
      omega
    have hx2_ne : ep t2 x ≠ ep t2 t0 := by
      intro h20
      exact ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
        e2x e2y e02.symm hxy hxt0 hyt0 h2xy h20.symm
    have hy2_ne : ep t2 y ≠ ep t2 t0 := h2xy ▸ hx2_ne
    have hx1_eq : ep t1 x = ep t1 t0 := by
      rcases hcx.2.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hx2_ne h).elim
    have hy1_eq : ep t1 y = ep t1 t0 := by
      rcases hcy.2.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hy2_ne h).elim
    exact ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e1x e1y e01.symm hxy hxt0 hyt0 (hx1_eq.trans hy1_eq.symm) hx1_eq.symm
private lemma path4_of_switch_c3
    {W : Type*} [DecidableEq W]
    (H T U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {v a b : Fin m}
    (eva : Q.Adj v a) (evb : Q.Adj v b) (eab : Q.Adj a b)
    (hsw_v : ep v a ≠ ep v b) :
    ∃ x1 x2 x3 : W,
      (q x1 = a ∨ q x1 = b) ∧ (q x2 = a ∨ q x2 = b) ∧ (q x3 = a ∨ q x3 = b) ∧
      x1 ≠ x2 ∧ x2 ≠ x3 ∧ x1 ≠ x3 ∧
      H.Adj (ep v a) x1 ∧ H.Adj x1 x2 ∧ H.Adj x2 x3 ∧ H.Adj x3 (ep v b) := by
  have hc3 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch eva eab evb.symm
  rw [if_pos hsw_v.symm] at hc3
  have hab_ne : a ≠ b := Q.ne_of_adj eab
  have hT_adj : ∀ {u w : W}, q u = q w → u ≠ w → H.Adj u w := by
    intro u w hq hne
    rcases (hq_eq_iff u w).mp hq with rfl | hT
    · exact (hne rfl).elim
    · exact hH_of_T u w hT
  by_cases ha : ep a v ≠ ep a b
  · rw [if_pos ha] at hc3
    have hb : ep b a = ep b v := by
      by_contra hne
      rw [if_pos hne] at hc3
      omega
    refine ⟨ep a v, ep a b, ep b v,
      Or.inl (hep_q a v eva.symm), Or.inl (hep_q a b eab), Or.inr (hep_q b v evb.symm),
      ha, ?_, ?_,
      hH_of_U _ _ (hep_adj v a eva),
      hT_adj ((hep_q a v eva.symm).trans (hep_q a b eab).symm) ha,
      ?_,
      hH_of_U _ _ (hep_adj b v evb.symm)⟩
    · intro h; exact hab_ne ((hep_q a b eab).symm.trans ((congrArg q h).trans (hep_q b v evb.symm)))
    · intro h; exact hab_ne ((hep_q a v eva.symm).symm.trans ((congrArg q h).trans (hep_q b v evb.symm)))
    · rw [← hb]; exact hH_of_U _ _ (hep_adj a b eab)
  · push Not at ha
    rw [if_neg (not_not.mpr ha)] at hc3
    have hb : ep b a ≠ ep b v := by
      intro hne
      rw [if_neg (not_not.mpr hne)] at hc3
      omega
    refine ⟨ep a v, ep b a, ep b v,
      Or.inl (hep_q a v eva.symm), Or.inr (hep_q b a eab.symm), Or.inr (hep_q b v evb.symm),
      ?_, hb, ?_,
      hH_of_U _ _ (hep_adj v a eva),
      ?_,
      hT_adj ((hep_q b a eab.symm).trans (hep_q b v evb.symm).symm) hb,
      hH_of_U _ _ (hep_adj b v evb.symm)⟩
    · intro h; exact hab_ne ((hep_q a v eva.symm).symm.trans ((congrArg q h).trans (hep_q b a eab.symm)))
    · intro h; exact hab_ne ((hep_q a v eva.symm).symm.trans ((congrArg q h).trans (hep_q b v evb.symm)))
    · rw [ha]; exact hH_of_U _ _ (hep_adj a b eab)
private lemma no_two_disjoint_switch_c3
    {W : Type*} [DecidableEq W]
    (H T U : SimpleGraph W)
    {m : ℕ} (Q : SimpleGraph (Fin m))
    (q : W → Fin m)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {v a1 b1 a2 b2 : Fin m}
    (eva1 : Q.Adj v a1) (evb1 : Q.Adj v b1) (eab1 : Q.Adj a1 b1)
    (eva2 : Q.Adj v a2) (evb2 : Q.Adj v b2) (eab2 : Q.Adj a2 b2)
    (hpa : ep v a1 = ep v a2) (hpb : ep v b1 = ep v b2)
    (hpne : ep v a1 ≠ ep v b1)
    (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2) :
    False := by
  have hpne2 : ep v a2 ≠ ep v b2 := by rw [← hpa, ← hpb]; exact hpne
  obtain ⟨x1, x2, x3, hqx1, hqx2, hqx3, hx12, hx23, hx13, hpx1, hx12e, hx23e, hx3r⟩ :=
    path4_of_switch_c3 H T U Q q hq_eq_iff hH_of_T hH_of_U ep hep_q hep_adj hswitch
      eva1 evb1 eab1 hpne
  obtain ⟨y1, y2, y3, hqy1, hqy2, hqy3, hy12, hy23, hy13, hpy1, hy12e, hy23e, hy3r⟩ :=
    path4_of_switch_c3 H T U Q q hq_eq_iff hH_of_T hH_of_U ep hep_q hep_adj hswitch
      eva2 evb2 eab2 hpne2
  rw [← hpa] at hpy1
  rw [← hpb] at hy3r
  let p := ep v a1
  let r := ep v b1
  have hqp : q p = v := hep_q v a1 eva1
  have hqr : q r = v := hep_q v b1 evb1
  have ha1b2 : a1 ≠ b2 := fun h => hpne (by rw [h, ← hpb])
  have hb1a2 : b1 ≠ a2 := fun h => hpne (by rw [hpa, ← h])
  have hdisj_v1 : ∀ {z : W}, (q z = a1 ∨ q z = b1) → q z ≠ v := by
    intro z hz hzv
    rcases hz with h | h
    · exact Q.ne_of_adj eva1 (hzv.symm.trans h)
    · exact Q.ne_of_adj evb1 (hzv.symm.trans h)
  have hdisj_v2 : ∀ {z : W}, (q z = a2 ∨ q z = b2) → q z ≠ v := by
    intro z hz hzv
    rcases hz with h | h
    · exact Q.ne_of_adj eva2 (hzv.symm.trans h)
    · exact Q.ne_of_adj evb2 (hzv.symm.trans h)
  have hdisj_12 : ∀ {z1 z2 : W}, (q z1 = a1 ∨ q z1 = b1) → (q z2 = a2 ∨ q z2 = b2) → z1 ≠ z2 := by
    intro z1 z2 h1 h2 heq
    have hqeq : q z1 = q z2 := congrArg q heq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ha12 (h1.symm.trans (hqeq.trans h2))
    · exact ha1b2 (h1.symm.trans (hqeq.trans h2))
    · exact hb1a2 (h1.symm.trans (hqeq.trans h2))
    · exact hb12 (h1.symm.trans (hqeq.trans h2))
  let f : Fin 8 → W := ![p, x1, x2, x3, r, y3, y2, y1]
  have hfi : Function.Injective f := by
    have hpx1_ne : p ≠ x1 := fun h => hdisj_v1 hqx1 (congrArg q h.symm |>.trans hqp)
    have hpx2_ne : p ≠ x2 := fun h => hdisj_v1 hqx2 (congrArg q h.symm |>.trans hqp)
    have hpx3_ne : p ≠ x3 := fun h => hdisj_v1 hqx3 (congrArg q h.symm |>.trans hqp)
    have hpy3_ne : p ≠ y3 := fun h => hdisj_v2 hqy3 (congrArg q h.symm |>.trans hqp)
    have hpy2_ne : p ≠ y2 := fun h => hdisj_v2 hqy2 (congrArg q h.symm |>.trans hqp)
    have hpy1_ne : p ≠ y1 := fun h => hdisj_v2 hqy1 (congrArg q h.symm |>.trans hqp)
    have hrx1_ne : x1 ≠ r := fun h => hdisj_v1 hqx1 (congrArg q h |>.trans hqr)
    have hrx2_ne : x2 ≠ r := fun h => hdisj_v1 hqx2 (congrArg q h |>.trans hqr)
    have hrx3_ne : x3 ≠ r := fun h => hdisj_v1 hqx3 (congrArg q h |>.trans hqr)
    have hry3_ne : r ≠ y3 := fun h => hdisj_v2 hqy3 (congrArg q h.symm |>.trans hqr)
    have hry2_ne : r ≠ y2 := fun h => hdisj_v2 hqy2 (congrArg q h.symm |>.trans hqr)
    have hry1_ne : r ≠ y1 := fun h => hdisj_v2 hqy1 (congrArg q h.symm |>.trans hqr)
    have hx1y3 : x1 ≠ y3 := hdisj_12 hqx1 hqy3
    have hx1y2 : x1 ≠ y2 := hdisj_12 hqx1 hqy2
    have hx1y1 : x1 ≠ y1 := hdisj_12 hqx1 hqy1
    have hx2y3 : x2 ≠ y3 := hdisj_12 hqx2 hqy3
    have hx2y2 : x2 ≠ y2 := hdisj_12 hqx2 hqy2
    have hx2y1 : x2 ≠ y1 := hdisj_12 hqx2 hqy1
    have hx3y3 : x3 ≠ y3 := hdisj_12 hqx3 hqy3
    have hx3y2 : x3 ≠ y2 := hdisj_12 hqx3 hqy2
    have hx3y1 : x3 ≠ y1 := hdisj_12 hqx3 hqy1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact absurd hij ‹_›
      | exact absurd hij.symm ‹_›
  have hf_step : ∀ i : Fin 8, H.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i <;> simp [f, p, r]
    · exact hpx1
    · exact hx12e
    · exact hx23e
    · exact hx3r
    · exact hy3r.symm
    · exact hy23e.symm
    · exact hy12e.symm
    · exact hpy1.symm
  have hcopy : SimpleGraph.cycleGraph 8 ⊑ H := by
    refine ⟨⟨⟨f, ?_⟩, hfi⟩⟩
    intro a b hab
    have hcases : ∀ x y : Fin 8, (cycleGraph 8).Adj x y → y = x + 1 ∨ x = y + 1 := by decide
    rcases hcases a b hab with rfl | rfl
    · exact hf_step a
    · exact (hf_step b).symm
  exact hno8 hcopy
private lemma thirty_eight_of_c3_free_c4_oriented
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    (htri : ∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    {t0 t1 t2 t3 : Fin m}
    (e01 : Q.Adj t0 t1) (e12 : Q.Adj t1 t2) (e23 : Q.Adj t2 t3) (e30 : Q.Adj t3 t0)
    (h02 : t0 ≠ t2) (h13 : t1 ≠ t3)
    (hsw0 : ep t0 t3 ≠ ep t0 t1)
    (hns1 : ep t1 t0 = ep t1 t2)
    (hns2 : ep t2 t1 = ep t2 t3)
    (hns3 : ep t3 t2 = ep t3 t0) :
    38 ≤ m := by
  classical
  have h01 : t0 ≠ t1 := Q.ne_of_adj e01
  have h12 : t1 ≠ t2 := Q.ne_of_adj e12
  have h23 : t2 ≠ t3 := Q.ne_of_adj e23
  have h30 : t3 ≠ t0 := Q.ne_of_adj e30
  let C4 : Finset (Fin m) := {t0, t1, t2, t3}
  let N0 : Finset (Fin m) := Q.neighborFinset t0 \ {t1, t3}
  let N1 : Finset (Fin m) := Q.neighborFinset t1 \ {t0, t2}
  let N2 : Finset (Fin m) := Q.neighborFinset t2 \ {t1, t3}
  let N3 : Finset (Fin m) := Q.neighborFinset t3 \ {t2, t0}
  have hC4_card : C4.card = 4 := by
    simp only [C4]
    rw [card_insert_of_notMem (by simp [h01, h02, h30.symm]),
      card_insert_of_notMem (by simp [h12, h13]),
      card_pair h23]
  have hN0_card : N0.card = 4 := by
    have hsub : ({t1, t3} : Finset (Fin m)) ⊆ Q.neighborFinset t0 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e01
      · exact (Q.mem_neighborFinset _ _).mpr e30.symm
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t0, card_pair h13]
  have hN1_card : N1.card = 4 := by
    have hsub : ({t0, t2} : Finset (Fin m)) ⊆ Q.neighborFinset t1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e01.symm
      · exact (Q.mem_neighborFinset _ _).mpr e12
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t1, card_pair h02]
  have hN2_card : N2.card = 4 := by
    have hsub : ({t1, t3} : Finset (Fin m)) ⊆ Q.neighborFinset t2 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e12.symm
      · exact (Q.mem_neighborFinset _ _).mpr e23
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t2, card_pair h13]
  have hN3_card : N3.card = 4 := by
    have hsub : ({t2, t0} : Finset (Fin m)) ⊆ Q.neighborFinset t3 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e23.symm
      · exact (Q.mem_neighborFinset _ _).mpr e30
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t3, card_pair h02.symm]
  have hC4_N0 : Disjoint C4 N0 := by
    rw [Finset.disjoint_left]; intro x hx hx0
    have e0x : Q.Adj t0 x := (Q.mem_neighborFinset t0 x).mp (mem_sdiff.mp hx0).1
    simp only [C4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Q.loopless.irrefl _ e0x
    · exact (mem_sdiff.mp hx0).2 (by simp)
    · exact htri _ _ _ e01 e12 e0x.symm
    · exact (mem_sdiff.mp hx0).2 (by simp)
  have hC4_N1 : Disjoint C4 N1 := by
    rw [Finset.disjoint_left]; intro x hx hx1
    have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx1).1
    simp only [C4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem_sdiff.mp hx1).2 (by simp)
    · exact Q.loopless.irrefl _ e1x
    · exact (mem_sdiff.mp hx1).2 (by simp)
    · exact htri _ _ _ e12 e23 e1x.symm
  have hC4_N2 : Disjoint C4 N2 := by
    rw [Finset.disjoint_left]; intro x hx hx2
    have e2x : Q.Adj t2 x := (Q.mem_neighborFinset t2 x).mp (mem_sdiff.mp hx2).1
    simp only [C4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact htri _ _ _ e01 e12 e2x
    · exact (mem_sdiff.mp hx2).2 (by simp)
    · exact Q.loopless.irrefl _ e2x
    · exact (mem_sdiff.mp hx2).2 (by simp)
  have hC4_N3 : Disjoint C4 N3 := by
    rw [Finset.disjoint_left]; intro x hx hx3
    have e3x : Q.Adj t3 x := (Q.mem_neighborFinset t3 x).mp (mem_sdiff.mp hx3).1
    simp only [C4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem_sdiff.mp hx3).2 (by simp)
    · exact htri _ _ _ e12 e23 e3x
    · exact (mem_sdiff.mp hx3).2 (by simp)
    · exact Q.loopless.irrefl _ e3x
  have hep_N1 : ∀ x ∈ N1, ep t1 x ≠ ep t1 t0 ∧ ep t1 x ≠ ep t1 t2 := by
    intro x hx
    have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx).1
    have hx0 : x ≠ t0 := fun h => (mem_sdiff.mp hx).2 (by simp [h])
    have hx2 : x ≠ t2 := fun h => (mem_sdiff.mp hx).2 (by simp [h])
    have h1 := ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e01.symm e12 e1x h02 hx0.symm hx2.symm hns1
    exact ⟨h1, by rwa [← hns1]⟩
  have hep_N2 : ∀ u ∈ N2, ep t2 u ≠ ep t2 t1 ∧ ep t2 u ≠ ep t2 t3 := by
    intro u hu
    have e2u : Q.Adj t2 u := (Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp hu).1
    have hu1 : u ≠ t1 := fun h => (mem_sdiff.mp hu).2 (by simp [h])
    have hu3 : u ≠ t3 := fun h => (mem_sdiff.mp hu).2 (by simp [h])
    have h1 := ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e12.symm e23 e2u h13 hu1.symm hu3.symm hns2
    exact ⟨h1, by rwa [← hns2]⟩
  have hep_N3 : ∀ y ∈ N3, ep t3 y ≠ ep t3 t2 ∧ ep t3 y ≠ ep t3 t0 := by
    intro y hy
    have e3y : Q.Adj t3 y := (Q.mem_neighborFinset t3 y).mp (mem_sdiff.mp hy).1
    have hy2 : y ≠ t2 := fun h => (mem_sdiff.mp hy).2 (by simp [h])
    have hy0 : y ≠ t0 := fun h => (mem_sdiff.mp hy).2 (by simp [h])
    have h1 := ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e23.symm e30 e3y h02.symm hy2.symm hy0.symm hns3
    exact ⟨h1, by rwa [← hns3]⟩
  have hN0_N1 : Disjoint N0 N1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    exact htri t0 t1 x e01 ((Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx1).1)
      ((Q.mem_neighborFinset t0 x).mp (mem_sdiff.mp hx0).1).symm
  have hN1_N2 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact htri t1 t2 x e12 ((Q.mem_neighborFinset t2 x).mp (mem_sdiff.mp hx2).1)
      ((Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx1).1).symm
  have hN2_N3 : Disjoint N2 N3 := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    exact htri t2 t3 x e23 ((Q.mem_neighborFinset t3 x).mp (mem_sdiff.mp hx3).1)
      ((Q.mem_neighborFinset t2 x).mp (mem_sdiff.mp hx2).1).symm
  have hN3_N0 : Disjoint N3 N0 := by
    rw [Finset.disjoint_left]; intro x hx3 hx0
    exact htri t3 t0 x e30 ((Q.mem_neighborFinset t0 x).mp (mem_sdiff.mp hx0).1)
      ((Q.mem_neighborFinset t3 x).mp (mem_sdiff.mp hx3).1).symm
  have hN1_N3 : Disjoint N1 N3 := by
    rw [Finset.disjoint_left]; intro u hu1 hu3
    have e1u : Q.Adj t1 u := (Q.mem_neighborFinset t1 u).mp (mem_sdiff.mp hu1).1
    have e3u : Q.Adj t3 u := (Q.mem_neighborFinset t3 u).mp (mem_sdiff.mp hu3).1
    have hu2 : u ≠ t2 := fun h => (mem_sdiff.mp hu1).2 (by simp [h])
    have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e12 e23 e3u e1u.symm h13 hu2.symm
    have h1 := (hep_N1 u hu1).2
    have h3 := (hep_N3 u hu3).1
    rw [if_pos h1, if_pos h3.symm] at hc4
    omega
  have hN0_N2 : Disjoint N0 N2 := by
    rw [Finset.disjoint_left]; intro u hu0 hu2
    have e0u : Q.Adj t0 u := (Q.mem_neighborFinset t0 u).mp (mem_sdiff.mp hu0).1
    have e2u : Q.Adj t2 u := (Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp hu2).1
    have hu1 : u ≠ t1 := fun h => (mem_sdiff.mp hu0).2 (by simp [h])
    have hu3 : u ≠ t3 := fun h => (mem_sdiff.mp hu0).2 (by simp [h])
    have hc4a := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e01 e12 e2u e0u.symm h02 hu1.symm
    have h2a := (hep_N2 u hu2).1
    rw [if_pos h2a.symm] at hc4a
    have heq1 : ep t0 u = ep t0 t1 := by
      by_contra hne; rw [if_pos hne] at hc4a; omega
    have hc4b := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e30.symm e23.symm e2u e0u.symm h02 hu3.symm
    have h2b := (hep_N2 u hu2).2
    rw [if_pos h2b.symm] at hc4b
    have heq3 : ep t0 u = ep t0 t3 := by
      by_contra hne; rw [if_pos hne] at hc4b; omega
    exact hsw0 (heq3.symm.trans heq1)
  let S : Fin m → Fin m → Finset (Fin m) := fun u p =>
    (Q.neighborFinset u).filter fun w => ep u w ≠ ep u p
  let U2 : Finset (Fin m) := N2.biUnion fun u => S u t2
  let L2_N2 : Finset (Fin m) := U2 \ N0
  have hU2_card : U2.card = 16 := by
    rw [card_biUnion]
    · have hterm : ∀ u ∈ N2, (S u t2).card = 4 := fun u hu =>
        card_switch_nbrs_eq_four U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj
          ((Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp hu).1).symm
      rw [sum_congr rfl hterm, sum_const, hN2_card, smul_eq_mul]
    · intro u1 hu1 u2 hu2 hne
      exact switch_nbrs_disjoint H U Q q hH_of_U ep hep_q hep_adj hswitch
        ((Q.mem_neighborFinset t2 u1).mp (mem_sdiff.mp hu1).1)
        ((Q.mem_neighborFinset t2 u2).mp (mem_sdiff.mp hu2).1) hne
  have hU2_inter_N0_card : (U2 ∩ N0).card ≤ 2 := by
    let N0_p2 : Finset (Fin m) := N0.filter fun v => ep t0 v ≠ ep t0 t1 ∧ ep t0 v ≠ ep t0 t3
    have hsub : U2 ∩ N0 ⊆ N0_p2 := by
      intro w hw
      have hwU2 := (mem_inter.mp hw).1
      have hwN0 := (mem_inter.mp hw).2
      obtain ⟨u, huN2, hwuS⟩ := mem_biUnion.mp hwU2
      have e2u : Q.Adj t2 u := (Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp huN2).1
      have euw : Q.Adj u w := (Q.mem_neighborFinset u w).mp (mem_filter.mp hwuS).1
      have hsw_u : ep u w ≠ ep u t2 := (mem_filter.mp hwuS).2
      have e0w : Q.Adj t0 w := (Q.mem_neighborFinset t0 w).mp (mem_sdiff.mp hwN0).1
      have hu_not_C4 : u ∉ C4 := Finset.disjoint_right.mp hC4_N2 huN2
      have hw_not_C4 : w ∉ C4 := Finset.disjoint_right.mp hC4_N0 hwN0
      have huw_ne : u ≠ w := Q.ne_of_adj euw
      refine mem_filter.mpr ⟨hwN0, ?_, ?_⟩
      · intro heq1
        have hnd : ([t0, t1, t2, u, w] : List (Fin m)).Nodup := by
          have ht0u : t0 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht1u : t1 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht2u : t2 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht0w : t0 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          have ht1w : t1 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          have ht2w : t2 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          simp [h01, h02, ht0u, ht0w, h12, ht1u, ht1w, ht2u, ht2w, huw_ne]
        have hc5 := switch_c5_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
          e01 e12 e2u euw e0w.symm hnd
        rw [if_neg (not_not.mpr heq1), if_neg (not_not.mpr hns1),
          if_pos (hep_N2 u huN2).1.symm, if_pos hsw_u.symm] at hc5
        split_ifs at hc5 <;> omega
      · intro heq3
        have hnd : ([t0, t3, t2, u, w] : List (Fin m)).Nodup := by
          have ht0u : t0 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht3u : t3 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht2u : t2 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
          have ht0w : t0 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          have ht3w : t3 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          have ht2w : t2 ≠ w := fun h => hw_not_C4 (by simp [C4, h.symm])
          simp [h30.symm, h02, ht0u, ht0w, h23.symm, ht3u, ht3w, ht2u, ht2w, huw_ne]
        have hc5 := switch_c5_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
          e30.symm e23.symm e2u euw e0w.symm hnd
        rw [if_neg (not_not.mpr heq3), if_neg (not_not.mpr hns3.symm),
          if_pos (hep_N2 u huN2).2.symm, if_pos hsw_u.symm] at hc5
        split_ifs at hc5 <;> omega
    obtain ⟨b0, b1, b2, b3, hN0_eq, hnd0, ep_b0, ep_b1, _ep_b23, _ep_b2ne1, _ep_b2ne3⟩ :=
      exists_port_decomp_diff U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj
        e01 e30.symm hsw0.symm
    have hsub2 : N0_p2 ⊆ ({b2, b3} : Finset (Fin m)) := by
      intro v hv
      have hvN0 : v ∈ N0 := (mem_filter.mp hv).1
      have hne1 : ep t0 v ≠ ep t0 t1 := (mem_filter.mp hv).2.1
      have hne3 : ep t0 v ≠ ep t0 t3 := (mem_filter.mp hv).2.2
      change v ∈ Q.neighborFinset t0 \ {t1, t3} at hvN0
      rw [hN0_eq] at hvN0
      simp only [mem_insert, mem_singleton] at hvN0 ⊢
      rcases hvN0 with rfl | rfl | rfl | rfl
      · exact (hne1 ep_b0).elim
      · exact (hne3 ep_b1).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    calc (U2 ∩ N0).card ≤ N0_p2.card := card_le_card hsub
      _ ≤ ({b2, b3} : Finset (Fin m)).card := card_le_card hsub2
      _ ≤ 2 := card_le_two
  have hL2_N2_card : 14 ≤ L2_N2.card := by
    have h := card_sdiff_add_card_inter U2 N0
    change L2_N2.card + (U2 ∩ N0).card = U2.card at h
    omega
  have hL2_N2_disj : Disjoint L2_N2 (C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3) := by
    rw [Finset.disjoint_left]
    intro w hwL hw_bad
    have hwU2 := (mem_sdiff.mp hwL).1
    have hw_not_N0 := (mem_sdiff.mp hwL).2
    obtain ⟨u, huN2, hwuS⟩ := mem_biUnion.mp hwU2
    have e2u : Q.Adj t2 u := (Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp huN2).1
    have euw : Q.Adj u w := (Q.mem_neighborFinset u w).mp (mem_filter.mp hwuS).1
    have hsw_u : ep u w ≠ ep u t2 := (mem_filter.mp hwuS).2
    simp only [mem_union] at hw_bad
    rcases hw_bad with (((hwC4 | hwN0) | hwN1) | hwN2) | hwN3
    · simp only [C4, mem_insert, mem_singleton] at hwC4
      rcases hwC4 with rfl | rfl | rfl | rfl
      · have huN0 : u ∈ N0 := mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ u).mpr euw.symm, by
          intro h; exact Finset.disjoint_right.mp hC4_N2 huN2 (by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> simp [C4])⟩
        exact Finset.disjoint_left.mp hN0_N2 huN0 huN2
      · exact htri _ _ u e12 e2u euw
      · exact hsw_u rfl
      · exact htri _ _ u e23.symm e2u euw
    · exact hw_not_N0 hwN0
    · have e1w : Q.Adj t1 w := (Q.mem_neighborFinset t1 w).mp (mem_sdiff.mp hwN1).1
      have ht1u : t1 ≠ u := fun h => Finset.disjoint_right.mp hC4_N2 huN2 (by simp [C4, h.symm])
      have ht2w : t2 ≠ w := fun h => Finset.disjoint_right.mp hC4_N1 hwN1 (by simp [C4, h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e12 e2u euw e1w.symm ht1u ht2w
      rw [if_pos (hep_N2 u huN2).1.symm, if_pos hsw_u.symm] at hc4
      omega
    · exact htri t2 u w e2u euw ((Q.mem_neighborFinset t2 w).mp (mem_sdiff.mp hwN2).1).symm
    · have e3w : Q.Adj t3 w := (Q.mem_neighborFinset t3 w).mp (mem_sdiff.mp hwN3).1
      have ht3u : t3 ≠ u := fun h => Finset.disjoint_right.mp hC4_N2 huN2 (by simp [C4, h.symm])
      have ht2w : t2 ≠ w := fun h => Finset.disjoint_right.mp hC4_N3 hwN3 (by simp [C4, h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e23.symm e2u euw e3w.symm ht3u ht2w
      rw [if_pos (hep_N2 u huN2).2.symm, if_pos hsw_u.symm] at hc4
      omega
  let U1 : Finset (Fin m) := N1.biUnion fun x => S x t1
  let L2_N1 : Finset (Fin m) := U1 \ N3
  have hU1_card : U1.card = 16 := by
    rw [card_biUnion]
    · have hterm : ∀ x ∈ N1, (S x t1).card = 4 := fun x hx =>
        card_switch_nbrs_eq_four U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj
          ((Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hx).1).symm
      rw [sum_congr rfl hterm, sum_const, hN1_card, smul_eq_mul]
    · intro x1 hx1 x2 hx2 hne
      exact switch_nbrs_disjoint H U Q q hH_of_U ep hep_q hep_adj hswitch
        ((Q.mem_neighborFinset t1 x1).mp (mem_sdiff.mp hx1).1)
        ((Q.mem_neighborFinset t1 x2).mp (mem_sdiff.mp hx2).1) hne
  have hL2_N1_card : 12 ≤ L2_N1.card := by
    have h := card_sdiff_add_card_inter U1 N3
    change L2_N1.card + (U1 ∩ N3).card = U1.card at h
    have hle : (U1 ∩ N3).card ≤ N3.card := card_le_card inter_subset_right
    omega
  have hL2_N1_disj : Disjoint L2_N1 (C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3) := by
    rw [Finset.disjoint_left]
    intro w hwL hw_bad
    have hwU1 := (mem_sdiff.mp hwL).1
    have hw_not_N3 := (mem_sdiff.mp hwL).2
    obtain ⟨x, hxN1, hwxS⟩ := mem_biUnion.mp hwU1
    have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hxN1).1
    have exw : Q.Adj x w := (Q.mem_neighborFinset x w).mp (mem_filter.mp hwxS).1
    have hsw_x : ep x w ≠ ep x t1 := (mem_filter.mp hwxS).2
    simp only [mem_union] at hw_bad
    rcases hw_bad with (((hwC4 | hwN0) | hwN1) | hwN2) | hwN3
    · simp only [C4, mem_insert, mem_singleton] at hwC4
      rcases hwC4 with rfl | rfl | rfl | rfl
      · exact htri _ _ x e01 e1x exw
      · exact hsw_x rfl
      · exact htri _ _ x e12.symm e1x exw
      · have hxN3 : x ∈ N3 := mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ x).mpr exw.symm, by
          intro h; exact Finset.disjoint_right.mp hC4_N1 hxN1 (by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> simp [C4])⟩
        exact Finset.disjoint_left.mp hN1_N3 hxN1 hxN3
    · have e0w : Q.Adj t0 w := (Q.mem_neighborFinset t0 w).mp (mem_sdiff.mp hwN0).1
      have ht0x : t0 ≠ x := fun h => Finset.disjoint_right.mp hC4_N1 hxN1 (by simp [C4, h.symm])
      have ht1w : t1 ≠ w := fun h => Finset.disjoint_right.mp hC4_N0 hwN0 (by simp [C4, h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e01 e1x exw e0w.symm ht0x ht1w
      rw [if_pos (hep_N1 x hxN1).1.symm, if_pos hsw_x.symm] at hc4
      omega
    · exact htri t1 x w e1x exw ((Q.mem_neighborFinset t1 w).mp (mem_sdiff.mp hwN1).1).symm
    · have e2w : Q.Adj t2 w := (Q.mem_neighborFinset t2 w).mp (mem_sdiff.mp hwN2).1
      have ht2x : t2 ≠ x := fun h => Finset.disjoint_right.mp hC4_N1 hxN1 (by simp [C4, h.symm])
      have ht1w : t1 ≠ w := fun h => Finset.disjoint_right.mp hC4_N2 hwN2 (by simp [C4, h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e12.symm e1x exw e2w.symm ht2x ht1w
      rw [if_pos (hep_N1 x hxN1).2.symm, if_pos hsw_x.symm] at hc4
      omega
    · exact hw_not_N3 hwN3
  have hL2_N1_N2 : Disjoint L2_N1 L2_N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hw_not_base : w ∉ C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3 := Finset.disjoint_left.mp hL2_N1_disj hw1
    obtain ⟨x, hxN1, hwxS⟩ := mem_biUnion.mp (mem_sdiff.mp hw1).1
    obtain ⟨u, huN2, hwuS⟩ := mem_biUnion.mp (mem_sdiff.mp hw2).1
    have e1x : Q.Adj t1 x := (Q.mem_neighborFinset t1 x).mp (mem_sdiff.mp hxN1).1
    have exw : Q.Adj x w := (Q.mem_neighborFinset x w).mp (mem_filter.mp hwxS).1
    have hsw_x : ep x w ≠ ep x t1 := (mem_filter.mp hwxS).2
    have e2u : Q.Adj t2 u := (Q.mem_neighborFinset t2 u).mp (mem_sdiff.mp huN2).1
    have euw : Q.Adj u w := (Q.mem_neighborFinset u w).mp (mem_filter.mp hwuS).1
    have hsw_u : ep u w ≠ ep u t2 := (mem_filter.mp hwuS).2
    have hx_not_C4 : x ∉ C4 := Finset.disjoint_right.mp hC4_N1 hxN1
    have hu_not_C4 : u ∉ C4 := Finset.disjoint_right.mp hC4_N2 huN2
    have hxu : x ≠ u := fun h => Finset.disjoint_left.mp hN1_N2 hxN1 (h ▸ huN2)
    have hnd : ([t0, t1, x, w, u, t2, t3] : List (Fin m)).Nodup := by
      have ht0x : t0 ≠ x := fun h => hx_not_C4 (by simp [C4, h.symm])
      have ht1x : t1 ≠ x := fun h => hx_not_C4 (by simp [C4, h.symm])
      have ht2x : t2 ≠ x := fun h => hx_not_C4 (by simp [C4, h.symm])
      have ht3x : t3 ≠ x := fun h => hx_not_C4 (by simp [C4, h.symm])
      have ht0u : t0 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
      have ht1u : t1 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
      have ht2u : t2 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
      have ht3u : t3 ≠ u := fun h => hu_not_C4 (by simp [C4, h.symm])
      have ht0w : t0 ≠ w := fun h => hw_not_base (by simp [C4, h.symm])
      have ht1w : t1 ≠ w := fun h => hw_not_base (by simp [C4, h.symm])
      have ht2w : t2 ≠ w := fun h => hw_not_base (by simp [C4, h.symm])
      have ht3w : t3 ≠ w := fun h => hw_not_base (by simp [C4, h.symm])
      simp [h01, h02, h30.symm, h12, h13, h23,
        ht0x, ht1x, ht2x.symm, ht3x.symm,
        ht0u, ht1u, ht2u.symm, ht3u.symm,
        ht0w, ht1w, ht2w.symm, ht3w.symm,
        hxu, Q.ne_of_adj exw, (Q.ne_of_adj euw).symm]
    have hc7 := switch_c7_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e01 e1x exw euw.symm e2u.symm e23 e30 hnd
    rw [if_pos hsw0, if_pos (hep_N1 x hxN1).1.symm, if_pos hsw_x.symm,
      if_pos hsw_u, if_pos (hep_N2 u huN2).2, if_neg (not_not.mpr hns3)] at hc7
    omega
  have hbase_card : (C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3).card = 20 := by
    have hd1 : Disjoint (C4 ∪ N0) N1 := Finset.disjoint_union_left.mpr ⟨hC4_N1, hN0_N1⟩
    have hd2 : Disjoint (C4 ∪ N0 ∪ N1) N2 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hC4_N2, hN0_N2⟩, hN1_N2⟩
    have hd3 : Disjoint (C4 ∪ N0 ∪ N1 ∪ N2) N3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hC4_N3, hN3_N0.symm⟩, hN1_N3⟩, hN2_N3⟩
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2,
      card_union_of_disjoint hd1, card_union_of_disjoint hC4_N0,
      hC4_card, hN0_card, hN1_card, hN2_card, hN3_card]
  have hd_all : Disjoint ((C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3) ∪ L2_N2) L2_N1 :=
    Finset.disjoint_union_left.mpr ⟨hL2_N1_disj.symm, hL2_N1_N2.symm⟩
  have hle : (((C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3) ∪ L2_N2) ∪ L2_N1).card ≤ m := by
    simpa [Fintype.card_fin] using card_le_univ (((C4 ∪ N0 ∪ N1 ∪ N2 ∪ N3) ∪ L2_N2) ∪ L2_N1)
  rw [card_union_of_disjoint hd_all, card_union_of_disjoint hL2_N2_disj.symm, hbase_card] at hle
  omega
private lemma thirty_eight_of_c3_free_has_c4
    {W : Type*} [Fintype W] [DecidableEq W]
    (H U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    (htri : ∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a)
    {t0 t1 t2 t3 : Fin m}
    (e01 : Q.Adj t0 t1) (e12 : Q.Adj t1 t2) (e23 : Q.Adj t2 t3) (e30 : Q.Adj t3 t0)
    (h02 : t0 ≠ t2) (h13 : t1 ≠ t3) :
    38 ≤ m := by
  have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch e01 e12 e23 e30 h02 h13
  by_cases h0 : ep t0 t3 ≠ ep t0 t1
  · rw [if_pos h0] at hc4
    have h1 : ep t1 t0 = ep t1 t2 := by by_contra h; rw [if_pos h] at hc4; omega
    have h2 : ep t2 t1 = ep t2 t3 := by by_contra h; rw [if_pos h] at hc4; omega
    have h3 : ep t3 t2 = ep t3 t0 := by by_contra h; rw [if_pos h] at hc4; omega
    exact thirty_eight_of_c3_free_c4_oriented H U Q q hfiber_card hQ_deg hU_deg hH_of_U
      ep hep_q hep_adj hswitch htri e01 e12 e23 e30 h02 h13 h0 h1 h2 h3
  · push Not at h0
    rw [if_neg (not_not.mpr h0)] at hc4
    by_cases h1 : ep t1 t0 ≠ ep t1 t2
    · rw [if_pos h1] at hc4
      have h2 : ep t2 t1 = ep t2 t3 := by by_contra h; rw [if_pos h] at hc4; omega
      have h3 : ep t3 t2 = ep t3 t0 := by by_contra h; rw [if_pos h] at hc4; omega
      exact thirty_eight_of_c3_free_c4_oriented H U Q q hfiber_card hQ_deg hU_deg hH_of_U
        ep hep_q hep_adj hswitch htri e12 e23 e30 e01 h13 h02.symm h1 h2 h3 h0
    · push Not at h1
      rw [if_neg (not_not.mpr h1)] at hc4
      by_cases h2 : ep t2 t1 ≠ ep t2 t3
      · rw [if_pos h2] at hc4
        have h3 : ep t3 t2 = ep t3 t0 := by by_contra h; rw [if_pos h] at hc4; omega
        exact thirty_eight_of_c3_free_c4_oriented H U Q q hfiber_card hQ_deg hU_deg hH_of_U
          ep hep_q hep_adj hswitch htri e23 e30 e01 e12 h02.symm h13.symm h2 h3 h0 h1
      · push Not at h2
        rw [if_neg (not_not.mpr h2)] at hc4
        have h3 : ep t3 t2 ≠ ep t3 t0 := by intro h; rw [if_neg (not_not.mpr h)] at hc4; omega
        exact thirty_eight_of_c3_free_c4_oriented H U Q q hfiber_card hQ_deg hU_deg hH_of_U
          ep hep_q hep_adj hswitch htri e30 e01 e12 e23 h13.symm h02 h3 h0 h1 h2
private lemma exists_M12_of_same_port_c3
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {t0 t1 t2 : Fin m}
    (e01 : Q.Adj t0 t1) (e02 : Q.Adj t0 t2) (e12 : Q.Adj t1 t2)
    (hns0 : ep t0 t1 = ep t0 t2) :
    let N0 := Q.neighborFinset t0 \ {t1, t2}
    let N1 := Q.neighborFinset t1 \ {t0, t2}
    let N2 := Q.neighborFinset t2 \ {t0, t1}
    ∃ M12 : Finset (Fin m),
      14 ≤ M12.card ∧
      Disjoint M12 ({t0, t1, t2} ∪ N0 ∪ (N1 ∪ N2)) ∧
      ∀ w ∈ M12, ∃ a ∈ N0, Q.Adj a w := by
  classical
  intro N0 N1 N2
  have h12 : t1 ≠ t2 := Q.ne_of_adj e12
  obtain ⟨p1a, p1b, p2a, p2b, hN0_eq, hnd0, hep1, hep2, hep12, hep1_ne0, hep2_ne0⟩ :=
    exists_port_decomp_same U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj e01 e02 h12 hns0
  have hN0_card : N0.card = 4 := by
    change (Q.neighborFinset t0 \ {t1, t2}).card = 4
    rw [hN0_eq]
    have h1 : p1a ≠ p1b ∧ p1a ≠ p2a ∧ p1a ≠ p2b ∧ p1b ≠ p2a ∧ p1b ≠ p2b ∧ p2a ≠ p2b := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd0
      exact ⟨hnd0.1.1, hnd0.1.2.1, hnd0.1.2.2, hnd0.2.1.1, hnd0.2.1.2, hnd0.2.2.1⟩
    rw [card_insert_of_notMem (by simp [h1.1, h1.2.1, h1.2.2.1]),
      card_insert_of_notMem (by simp [h1.2.2.2.1, h1.2.2.2.2.1]),
      card_pair h1.2.2.2.2.2]
  have hN0_eq' : N0 = {p1a, p1b, p2a, p2b} := hN0_eq
  have hp_mem : p1a ∈ N0 ∧ p1b ∈ N0 ∧ p2a ∈ N0 ∧ p2b ∈ N0 := by
    rw [hN0_eq']; simp
  have hp_adj : Q.Adj t0 p1a ∧ Q.Adj t0 p1b ∧ Q.Adj t0 p2a ∧ Q.Adj t0 p2b :=
    ⟨(Q.mem_neighborFinset t0 p1a).mp (mem_sdiff.mp hp_mem.1).1,
     (Q.mem_neighborFinset t0 p1b).mp (mem_sdiff.mp hp_mem.2.1).1,
     (Q.mem_neighborFinset t0 p2a).mp (mem_sdiff.mp hp_mem.2.2.1).1,
     (Q.mem_neighborFinset t0 p2b).mp (mem_sdiff.mp hp_mem.2.2.2).1⟩
  have hnd_pairs : p1a ≠ p1b ∧ p1a ≠ p2a ∧ p1a ≠ p2b ∧ p1b ≠ p2a ∧ p1b ≠ p2b ∧ p2a ≠ p2b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd0
    exact ⟨hnd0.1.1, hnd0.1.2.1, hnd0.1.2.2, hnd0.2.1.1, hnd0.2.1.2, hnd0.2.2.1⟩
  have hiso_t0 : ∀ a ∈ N0, ¬ Q.Adj t1 a ∧ ¬ Q.Adj t2 a := by
    intro a ha
    have e0a : Q.Adj t0 a := (Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp ha).1
    have ha1 : a ≠ t1 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    have ha2 : a ≠ t2 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    exact ⟨same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
        e01 e02 e12 hns0 e0a ha1 ha2,
      same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
        e02 e01 e12.symm hns0.symm e0a ha2 ha1⟩
  have hN0_disj_M0 : Disjoint N0 (N1 ∪ N2) := by
    rw [Finset.disjoint_left]
    intro a ha haM
    simp only [mem_union] at haM
    rcases haM with ha1 | ha2
    · exact (hiso_t0 a ha).1 ((Q.mem_neighborFinset t1 a).mp (mem_sdiff.mp ha1).1)
    · exact (hiso_t0 a ha).2 ((Q.mem_neighborFinset t2 a).mp (mem_sdiff.mp ha2).1)
  have hno_M0_adj_N0 : ∀ w ∈ N1 ∪ N2, ∀ a ∈ N0, ¬ Q.Adj a w := by
    intro w hwM a haN0 haw
    have e0a : Q.Adj t0 a := (Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp haN0).1
    have ha1 : a ≠ t1 := fun h => (mem_sdiff.mp haN0).2 (by simp [h])
    have ha2 : a ≠ t2 := fun h => (mem_sdiff.mp haN0).2 (by simp [h])
    simp only [mem_union] at hwM
    rcases hwM with hw1 | hw2
    · have e1w : Q.Adj t1 w := (Q.mem_neighborFinset t1 w).mp (mem_sdiff.mp hw1).1
      have hwt0 : w ≠ t0 := fun h => (mem_sdiff.mp hw1).2 (by simp [h])
      have hwt2 : w ≠ t2 := fun h => (mem_sdiff.mp hw1).2 (by simp [h])
      exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
        hswitch e01 e02 e12 hns0 e0a ha1 ha2 e1w haw hwt0 hwt2
    · have e2w : Q.Adj t2 w := (Q.mem_neighborFinset t2 w).mp (mem_sdiff.mp hw2).1
      have hwt0 : w ≠ t0 := fun h => (mem_sdiff.mp hw2).2 (by simp [h])
      have hwt1 : w ≠ t1 := fun h => (mem_sdiff.mp hw2).2 (by simp [h])
      exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
        hswitch e02 e01 e12.symm hns0.symm e0a ha2 ha1 e2w haw hwt0 hwt1
  by_cases hA : Q.Adj p1a p1b ∧ Q.Adj p2a p2b
  ·
    let M1a : Finset (Fin m) := Q.neighborFinset p1a \ {t0, p1b}
    let M1b : Finset (Fin m) := Q.neighborFinset p1b \ {t0, p1a}
    let M2a : Finset (Fin m) := Q.neighborFinset p2a \ {t0, p2b}
    let M2b : Finset (Fin m) := Q.neighborFinset p2b \ {t0, p2a}
    let M1 : Finset (Fin m) := M1a ∪ M1b
    let M2 : Finset (Fin m) := M2a ∪ M2b
    have hM1a_card : M1a.card = 4 := by
      have hsub : ({t0, p1b} : Finset (Fin m)) ⊆ Q.neighborFinset p1a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Q.mem_neighborFinset _ _).mpr hp_adj.1.symm
        · exact (Q.mem_neighborFinset _ _).mpr hA.1
      rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg p1a,
        card_pair (Q.ne_of_adj hp_adj.2.1)]
    have hM1b_card : M1b.card = 4 := by
      have hsub : ({t0, p1a} : Finset (Fin m)) ⊆ Q.neighborFinset p1b := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Q.mem_neighborFinset _ _).mpr hp_adj.2.1.symm
        · exact (Q.mem_neighborFinset _ _).mpr hA.1.symm
      rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg p1b,
        card_pair (Q.ne_of_adj hp_adj.1)]
    have hM2a_card : M2a.card = 4 := by
      have hsub : ({t0, p2b} : Finset (Fin m)) ⊆ Q.neighborFinset p2a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Q.mem_neighborFinset _ _).mpr hp_adj.2.2.1.symm
        · exact (Q.mem_neighborFinset _ _).mpr hA.2
      rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg p2a,
        card_pair (Q.ne_of_adj hp_adj.2.2.2)]
    have hM2b_card : M2b.card = 4 := by
      have hsub : ({t0, p2a} : Finset (Fin m)) ⊆ Q.neighborFinset p2b := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Q.mem_neighborFinset _ _).mpr hp_adj.2.2.2.symm
        · exact (Q.mem_neighborFinset _ _).mpr hA.2.symm
      rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg p2b,
        card_pair (Q.ne_of_adj hp_adj.2.2.1)]
    have hd1 : (M1a ∩ M1b).card ≤ 1 := (diamond_inter_card_le_one H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
      hp_adj.1 hp_adj.2.1 hA.1 hep1).2
    have hd2 : (M2a ∩ M2b).card ≤ 1 := (diamond_inter_card_le_one H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
      hp_adj.2.2.1 hp_adj.2.2.2 hA.2 hep2).2
    have hM1_card : 7 ≤ M1.card := by
      have hu := card_union_add_card_inter M1a M1b
      change M1.card + (M1a ∩ M1b).card = M1a.card + M1b.card at hu
      omega
    have hM2_card : 7 ≤ M2.card := by
      have hu := card_union_add_card_inter M2a M2b
      change M2.card + (M2a ∩ M2b).card = M2a.card + M2b.card at hu
      omega
    have hM1_disj_N0 : Disjoint M1 N0 := by
      rw [Finset.disjoint_left]
      intro w hwM1 hwN0
      rw [hN0_eq'] at hwN0
      simp only [M1, M1a, M1b, mem_union, mem_sdiff, Q.mem_neighborFinset,
        mem_insert, mem_singleton] at hwM1 hwN0
      rcases hwM1 with ⟨haw, hnot⟩ | ⟨hbw, hnot⟩
      · rcases hwN0 with rfl | rfl | rfl | rfl
        · exact Q.loopless.irrefl _ haw
        · exact hnot (Or.inr rfl)
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.1 hA.1 hep1 hp_adj.2.2.1 hnd_pairs.2.1.symm hnd_pairs.2.2.2.1.symm haw
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.1 hA.1 hep1 hp_adj.2.2.2 hnd_pairs.2.2.1.symm hnd_pairs.2.2.2.2.1.symm haw
      · rcases hwN0 with rfl | rfl | rfl | rfl
        · exact hnot (Or.inr rfl)
        · exact Q.loopless.irrefl _ hbw
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.1 hA.1.symm hep1.symm hp_adj.2.2.1 hnd_pairs.2.2.2.1.symm hnd_pairs.2.1.symm hbw
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.1 hA.1.symm hep1.symm hp_adj.2.2.2 hnd_pairs.2.2.2.2.1.symm hnd_pairs.2.2.1.symm hbw
    have hM2_disj_N0 : Disjoint M2 N0 := by
      rw [Finset.disjoint_left]
      intro w hwM2 hwN0
      rw [hN0_eq'] at hwN0
      simp only [M2, M2a, M2b, mem_union, mem_sdiff, Q.mem_neighborFinset,
        mem_insert, mem_singleton] at hwM2 hwN0
      rcases hwM2 with ⟨haw, hnot⟩ | ⟨hbw, hnot⟩
      · rcases hwN0 with rfl | rfl | rfl | rfl
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.2.1 hp_adj.2.2.2 hA.2 hep2 hp_adj.1 hnd_pairs.2.1 hnd_pairs.2.2.1 haw
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.2.1 hp_adj.2.2.2 hA.2 hep2 hp_adj.2.1 hnd_pairs.2.2.2.1 hnd_pairs.2.2.2.2.1 haw
        · exact Q.loopless.irrefl _ haw
        · exact hnot (Or.inr rfl)
      · rcases hwN0 with rfl | rfl | rfl | rfl
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.2.2 hp_adj.2.2.1 hA.2.symm hep2.symm hp_adj.1 hnd_pairs.2.2.1 hnd_pairs.2.1 hbw
        · exact same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.2.2 hp_adj.2.2.1 hA.2.symm hep2.symm hp_adj.2.1 hnd_pairs.2.2.2.2.1 hnd_pairs.2.2.2.1 hbw
        · exact hnot (Or.inr rfl)
        · exact Q.loopless.irrefl _ hbw
    have hM1_M2_disj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwnotN0 : w ∉ N0 := Finset.disjoint_left.mp hM1_disj_N0 hw1
      have hw_p1a : w ≠ p1a := fun h => hwnotN0 (h ▸ hp_mem.1)
      have hw_p1b : w ≠ p1b := fun h => hwnotN0 (h ▸ hp_mem.2.1)
      simp only [M1, M1a, M1b, M2, M2a, M2b, mem_union, mem_sdiff, Q.mem_neighborFinset] at hw1 hw2
      rcases hw1 with ⟨hw1a, hnot1a⟩ | ⟨hw1b, hnot1b⟩ <;> rcases hw2 with ⟨hw2a, _⟩ | ⟨hw2b, _⟩
      · exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
          hswitch hp_adj.1 hp_adj.2.1 hA.1 hep1 hp_adj.2.2.1 hnd_pairs.2.1.symm hnd_pairs.2.2.2.1.symm
          hw1a hw2a (fun h => hnot1a (by simp [h])) hw_p1b
      · exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
          hswitch hp_adj.1 hp_adj.2.1 hA.1 hep1 hp_adj.2.2.2 hnd_pairs.2.2.1.symm hnd_pairs.2.2.2.2.1.symm
          hw1a hw2b (fun h => hnot1a (by simp [h])) hw_p1b
      · exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
          hswitch hp_adj.2.1 hp_adj.1 hA.1.symm hep1.symm hp_adj.2.2.1 hnd_pairs.2.2.2.1.symm hnd_pairs.2.1.symm
          hw1b hw2a (fun h => hnot1b (by simp [h])) hw_p1a
      · exact no_common_nbr_of_same_port_c3_and_other_nbr H U Q q hU_deg hH_of_U ep hep_q hep_adj
          hswitch hp_adj.2.1 hp_adj.1 hA.1.symm hep1.symm hp_adj.2.2.2 hnd_pairs.2.2.2.2.1.symm hnd_pairs.2.2.1.symm
          hw1b hw2b (fun h => hnot1b (by simp [h])) hw_p1a
    refine ⟨M1 ∪ M2, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hM1_M2_disj]; omega
    · rw [Finset.disjoint_left]
      intro w hwM hwBad
      have hhex : ∃ a ∈ N0, Q.Adj a w ∧ w ≠ t0 := by
        simp only [M1, M2, M1a, M1b, M2a, M2b, mem_union, mem_sdiff, Q.mem_neighborFinset] at hwM
        rcases hwM with (⟨h, hn⟩ | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩)
        · exact ⟨p1a, hp_mem.1, h, fun heq => hn (by simp [heq])⟩
        · exact ⟨p1b, hp_mem.2.1, h, fun heq => hn (by simp [heq])⟩
        · exact ⟨p2a, hp_mem.2.2.1, h, fun heq => hn (by simp [heq])⟩
        · exact ⟨p2b, hp_mem.2.2.2, h, fun heq => hn (by simp [heq])⟩
      obtain ⟨a, haN0, haw, hwt0⟩ := hhex
      simp only [mem_union] at hwBad
      rcases hwBad with (hwC3 | hwN0) | hwM0
      · simp only [mem_insert, mem_singleton] at hwC3
        rcases hwC3 with rfl | rfl | rfl
        · exact hwt0 rfl
        · exact (hiso_t0 a haN0).1 haw.symm
        · exact (hiso_t0 a haN0).2 haw.symm
      · rcases mem_union.mp hwM with hw1 | hw2
        · exact Finset.disjoint_left.mp hM1_disj_N0 hw1 hwN0
        · exact Finset.disjoint_left.mp hM2_disj_N0 hw2 hwN0
      · exact hno_M0_adj_N0 w (mem_union.mpr hwM0) a haN0 haw
    · intro w hwM
      simp only [M1, M2, M1a, M1b, M2a, M2b, mem_union, mem_sdiff, Q.mem_neighborFinset] at hwM
      rcases hwM with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨p1a, hp_mem.1, h⟩
      · exact ⟨p1b, hp_mem.2.1, h⟩
      · exact ⟨p2a, hp_mem.2.2.1, h⟩
      · exact ⟨p2b, hp_mem.2.2.2, h⟩
  ·
    let S : Fin m → Finset (Fin m) := fun a =>
      (Q.neighborFinset a).filter fun w => ep a w ≠ ep a t0
    let U0 : Finset (Fin m) := N0.biUnion S
    let M12 : Finset (Fin m) := U0 \ N0
    have hS_disj : ∀ a1 ∈ N0, ∀ a2 ∈ N0, a1 ≠ a2 → Disjoint (S a1) (S a2) := by
      intro a1 ha1 a2 ha2 hne
      exact switch_nbrs_disjoint H U Q q hH_of_U ep hep_q hep_adj hswitch
        ((Q.mem_neighborFinset t0 a1).mp (mem_sdiff.mp ha1).1)
        ((Q.mem_neighborFinset t0 a2).mp (mem_sdiff.mp ha2).1) hne
    have hU0_card : U0.card = 16 := by
      rw [card_biUnion hS_disj]
      have hterm : ∀ a ∈ N0, (S a).card = 4 := fun a ha =>
        card_switch_nbrs_eq_four U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj
          ((Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp ha).1).symm
      rw [sum_congr rfl hterm, sum_const, hN0_card, smul_eq_mul]
    have hcap_eq : (U0 ∩ N0).card =
        (S p1a ∩ N0).card + (S p1b ∩ N0).card + (S p2a ∩ N0).card + (S p2b ∩ N0).card := by
      have hun : U0 ∩ N0 = N0.biUnion fun a => S a ∩ N0 := by
        ext w; simp [U0, mem_inter, mem_biUnion, and_comm, and_left_comm]
      rw [hun, card_biUnion (fun a1 ha1 a2 ha2 hne =>
        Disjoint.mono inter_subset_left inter_subset_left (hS_disj a1 ha1 a2 ha2 hne))]
      change ∑ a ∈ Q.neighborFinset t0 \ {t1, t2}, (S a ∩ N0).card = _
      rw [hN0_eq, sum_insert (by simp [hnd_pairs.1, hnd_pairs.2.1, hnd_pairs.2.2.1]),
        sum_insert (by simp [hnd_pairs.2.2.2.1, hnd_pairs.2.2.2.2.1]),
        sum_pair hnd_pairs.2.2.2.2.2]
      omega
    have hcap_le2 : (U0 ∩ N0).card ≤ 2 := by
      rw [hcap_eq]
      by_cases h1 : Q.Adj p1a p1b
      ·
        have h2 : ¬ Q.Adj p2a p2b := fun h2 => hA ⟨h1, h2⟩
        have hno_1a_2a : ¬ Q.Adj p1a p2a :=
          same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.1 h1 hep1 hp_adj.2.2.1 hnd_pairs.2.1.symm hnd_pairs.2.2.2.1.symm
        have hno_1a_2b : ¬ Q.Adj p1a p2b :=
          same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.1 h1 hep1 hp_adj.2.2.2 hnd_pairs.2.2.1.symm hnd_pairs.2.2.2.2.1.symm
        have hno_1b_2a : ¬ Q.Adj p1b p2a :=
          same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.1 h1.symm hep1.symm hp_adj.2.2.1 hnd_pairs.2.2.2.1.symm hnd_pairs.2.1.symm
        have hno_1b_2b : ¬ Q.Adj p1b p2b :=
          same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.1 h1.symm hep1.symm hp_adj.2.2.2 hnd_pairs.2.2.2.2.1.symm hnd_pairs.2.2.1.symm
        have hc1a : (S p1a ∩ N0).card ≤ 1 := by
          have hsub : S p1a ∩ N0 ⊆ {p1b} := by
            intro w hw
            have haw : Q.Adj p1a w := (Q.mem_neighborFinset p1a w).mp (mem_filter.mp (mem_inter.mp hw).1).1
            have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
            rw [hN0_eq'] at hwN0
            simp only [mem_insert, mem_singleton] at hwN0 ⊢
            rcases hwN0 with rfl | rfl | rfl | rfl
            · exact (Q.loopless.irrefl _ haw).elim
            · rfl
            · exact (hno_1a_2a haw).elim
            · exact (hno_1a_2b haw).elim
          exact (card_le_card hsub).trans (by simp)
        have hc1b : (S p1b ∩ N0).card ≤ 1 := by
          have hsub : S p1b ∩ N0 ⊆ {p1a} := by
            intro w hw
            have hbw : Q.Adj p1b w := (Q.mem_neighborFinset p1b w).mp (mem_filter.mp (mem_inter.mp hw).1).1
            have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
            rw [hN0_eq'] at hwN0
            simp only [mem_insert, mem_singleton] at hwN0 ⊢
            rcases hwN0 with rfl | rfl | rfl | rfl
            · rfl
            · exact (Q.loopless.irrefl _ hbw).elim
            · exact (hno_1b_2a hbw).elim
            · exact (hno_1b_2b hbw).elim
          exact (card_le_card hsub).trans (by simp)
        have hc2a : (S p2a ∩ N0).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro w hw
          have haw : Q.Adj p2a w := (Q.mem_neighborFinset p2a w).mp (mem_filter.mp (mem_inter.mp hw).1).1
          have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
          rw [hN0_eq'] at hwN0
          simp only [mem_insert, mem_singleton] at hwN0
          rcases hwN0 with rfl | rfl | rfl | rfl
          · exact hno_1a_2a haw.symm
          · exact hno_1b_2a haw.symm
          · exact Q.loopless.irrefl _ haw
          · exact h2 haw
        have hc2b : (S p2b ∩ N0).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro w hw
          have hbw : Q.Adj p2b w := (Q.mem_neighborFinset p2b w).mp (mem_filter.mp (mem_inter.mp hw).1).1
          have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
          rw [hN0_eq'] at hwN0
          simp only [mem_insert, mem_singleton] at hwN0
          rcases hwN0 with rfl | rfl | rfl | rfl
          · exact hno_1a_2b hbw.symm
          · exact hno_1b_2b hbw.symm
          · exact h2 hbw.symm
          · exact Q.loopless.irrefl _ hbw
        omega
      · by_cases h2 : Q.Adj p2a p2b
        ·
          have hno_2a_1a : ¬ Q.Adj p2a p1a :=
            same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
              hp_adj.2.2.1 hp_adj.2.2.2 h2 hep2 hp_adj.1 hnd_pairs.2.1 hnd_pairs.2.2.1
          have hno_2a_1b : ¬ Q.Adj p2a p1b :=
            same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
              hp_adj.2.2.1 hp_adj.2.2.2 h2 hep2 hp_adj.2.1 hnd_pairs.2.2.2.1 hnd_pairs.2.2.2.2.1
          have hno_2b_1a : ¬ Q.Adj p2b p1a :=
            same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
              hp_adj.2.2.2 hp_adj.2.2.1 h2.symm hep2.symm hp_adj.1 hnd_pairs.2.2.1 hnd_pairs.2.1
          have hno_2b_1b : ¬ Q.Adj p2b p1b :=
            same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
              hp_adj.2.2.2 hp_adj.2.2.1 h2.symm hep2.symm hp_adj.2.1 hnd_pairs.2.2.2.2.1 hnd_pairs.2.2.2.1
          have hc1a : (S p1a ∩ N0).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw
            have haw : Q.Adj p1a w := (Q.mem_neighborFinset p1a w).mp (mem_filter.mp (mem_inter.mp hw).1).1
            have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
            rw [hN0_eq'] at hwN0
            simp only [mem_insert, mem_singleton] at hwN0
            rcases hwN0 with rfl | rfl | rfl | rfl
            · exact Q.loopless.irrefl _ haw
            · exact h1 haw
            · exact hno_2a_1a haw.symm
            · exact hno_2b_1a haw.symm
          have hc1b : (S p1b ∩ N0).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw
            have hbw : Q.Adj p1b w := (Q.mem_neighborFinset p1b w).mp (mem_filter.mp (mem_inter.mp hw).1).1
            have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
            rw [hN0_eq'] at hwN0
            simp only [mem_insert, mem_singleton] at hwN0
            rcases hwN0 with rfl | rfl | rfl | rfl
            · exact h1 hbw.symm
            · exact Q.loopless.irrefl _ hbw
            · exact hno_2a_1b hbw.symm
            · exact hno_2b_1b hbw.symm
          have hc2a : (S p2a ∩ N0).card ≤ 1 := by
            have hsub : S p2a ∩ N0 ⊆ {p2b} := by
              intro w hw
              have haw : Q.Adj p2a w := (Q.mem_neighborFinset p2a w).mp (mem_filter.mp (mem_inter.mp hw).1).1
              have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
              rw [hN0_eq'] at hwN0
              simp only [mem_insert, mem_singleton] at hwN0 ⊢
              rcases hwN0 with rfl | rfl | rfl | rfl
              · exact (hno_2a_1a haw).elim
              · exact (hno_2a_1b haw).elim
              · exact (Q.loopless.irrefl _ haw).elim
              · rfl
            exact (card_le_card hsub).trans (by simp)
          have hc2b : (S p2b ∩ N0).card ≤ 1 := by
            have hsub : S p2b ∩ N0 ⊆ {p2a} := by
              intro w hw
              have hbw : Q.Adj p2b w := (Q.mem_neighborFinset p2b w).mp (mem_filter.mp (mem_inter.mp hw).1).1
              have hwN0 : w ∈ N0 := (mem_inter.mp hw).2
              rw [hN0_eq'] at hwN0
              simp only [mem_insert, mem_singleton] at hwN0 ⊢
              rcases hwN0 with rfl | rfl | rfl | rfl
              · exact (hno_2b_1a hbw).elim
              · exact (hno_2b_1b hbw).elim
              · rfl
              · exact (Q.loopless.irrefl _ hbw).elim
            exact (card_le_card hsub).trans (by simp)
          omega
        ·
          have hexp : ∀ a : Fin m, (S a ∩ N0).card =
              (if p1a ∈ S a then 1 else 0) + (if p1b ∈ S a then 1 else 0) +
              (if p2a ∈ S a then 1 else 0) + (if p2b ∈ S a then 1 else 0) := by
            intro a
            have hfilt : S a ∩ N0 = N0.filter (fun w => w ∈ S a) := by
              ext w; simp [mem_inter, mem_filter, and_comm]
            rw [hfilt, Finset.card_filter]
            change ∑ w ∈ Q.neighborFinset t0 \ {t1, t2}, (if w ∈ S a then 1 else 0) = _
            rw [hN0_eq, sum_insert (by simp [hnd_pairs.1, hnd_pairs.2.1, hnd_pairs.2.2.1]),
              sum_insert (by simp [hnd_pairs.2.2.2.1, hnd_pairs.2.2.2.2.1]),
              sum_pair hnd_pairs.2.2.2.2.2]
            omega
          rw [hexp p1a, hexp p1b, hexp p2a, hexp p2b]
          have hna : ∀ x y : Fin m, ¬ Q.Adj x y → y ∉ S x := fun x y hxy hmem =>
            hxy ((Q.mem_neighborFinset x y).mp (mem_filter.mp hmem).1)
          rw [if_neg (hna p1a p1a (Q.loopless.irrefl _)), if_neg (hna p1a p1b h1),
            if_neg (hna p1b p1a (fun h => h1 h.symm)), if_neg (hna p1b p1b (Q.loopless.irrefl _)),
            if_neg (hna p2a p2a (Q.loopless.irrefl _)), if_neg (hna p2a p2b h2),
            if_neg (hna p2b p2a (fun h => h2 h.symm)), if_neg (hna p2b p2b (Q.loopless.irrefl _))]
          have hp_1a2a := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.2.1 hep12
          have hp_1a2b := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
            hp_adj.1 hp_adj.2.2.2 (hep2 ▸ hep12)
          have hp_1b2a := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.2.2.1 (hep1 ▸ hep12)
          have hp_1b2b := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
            hp_adj.2.1 hp_adj.2.2.2 (hep1 ▸ hep2 ▸ hep12)
          have hno_m1 : ¬ (Q.Adj p1a p2a ∧ Q.Adj p1b p2b) := by
            rintro ⟨ea, eb⟩
            exact no_two_disjoint_switch_c3 H T U Q q hq_eq_iff hH_of_T hH_of_U hno8
              ep hep_q hep_adj hswitch
              hp_adj.1 hp_adj.2.2.1 ea hp_adj.2.1 hp_adj.2.2.2 eb
              hep1 hep2 hep12 hnd_pairs.1 hnd_pairs.2.2.2.2.2
          have hno_m2 : ¬ (Q.Adj p1a p2b ∧ Q.Adj p1b p2a) := by
            rintro ⟨ea, eb⟩
            exact no_two_disjoint_switch_c3 H T U Q q hq_eq_iff hH_of_T hH_of_U hno8
              ep hep_q hep_adj hswitch
              hp_adj.1 hp_adj.2.2.2 ea hp_adj.2.1 hp_adj.2.2.1 eb
              hep1 hep2.symm (hep2 ▸ hep12) hnd_pairs.1 hnd_pairs.2.2.2.2.2.symm
          change (if p2a ∈ S p1a then 1 else 0) + (if p1a ∈ S p2a then 1 else 0) = _ at hp_1a2a
          change (if p2b ∈ S p1a then 1 else 0) + (if p1a ∈ S p2b then 1 else 0) = _ at hp_1a2b
          change (if p2a ∈ S p1b then 1 else 0) + (if p1b ∈ S p2a then 1 else 0) = _ at hp_1b2a
          change (if p2b ∈ S p1b then 1 else 0) + (if p1b ∈ S p2b then 1 else 0) = _ at hp_1b2b
          by_cases e1a2a : Q.Adj p1a p2a <;> by_cases e1a2b : Q.Adj p1a p2b <;>
            by_cases e1b2a : Q.Adj p1b p2a <;> by_cases e1b2b : Q.Adj p1b p2b <;>
            simp only [e1a2a, e1a2b, e1b2a, e1b2b, ↓reduceIte] at hp_1a2a hp_1a2b hp_1b2a hp_1b2b
          all_goals first | exact (hno_m1 ⟨e1a2a, e1b2b⟩).elim | exact (hno_m2 ⟨e1a2b, e1b2a⟩).elim | omega
    have hM12_card : 14 ≤ M12.card := by
      have h := card_sdiff_add_card_inter U0 N0
      change M12.card + (U0 ∩ N0).card = U0.card at h
      omega
    refine ⟨M12, hM12_card, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hwM hwBad
      have hwU0 := (mem_sdiff.mp hwM).1
      have hw_not_N0 := (mem_sdiff.mp hwM).2
      obtain ⟨a, haN0, hwaS⟩ := mem_biUnion.mp hwU0
      have haw : Q.Adj a w := (Q.mem_neighborFinset a w).mp (mem_filter.mp hwaS).1
      have hsw_a : ep a w ≠ ep a t0 := (mem_filter.mp hwaS).2
      simp only [mem_union] at hwBad
      rcases hwBad with (hwC3 | hwN0) | hwM0
      · simp only [mem_insert, mem_singleton] at hwC3
        rcases hwC3 with rfl | rfl | rfl
        · exact hsw_a rfl
        · exact (hiso_t0 a haN0).1 haw.symm
        · exact (hiso_t0 a haN0).2 haw.symm
      · exact hw_not_N0 hwN0
      · exact hno_M0_adj_N0 w (mem_union.mpr hwM0) a haN0 haw
    · intro w hwM
      obtain ⟨a, haN0, hwaS⟩ := mem_biUnion.mp (mem_sdiff.mp hwM).1
      exact ⟨a, haN0, (Q.mem_neighborFinset a w).mp (mem_filter.mp hwaS).1⟩
private lemma thirty_eight_of_c3_oriented_diamond
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {t0 t1 t2 : Fin m}
    (e01 : Q.Adj t0 t1) (e02 : Q.Adj t0 t2) (e12 : Q.Adj t1 t2)
    (hns0 : ep t0 t1 = ep t0 t2)
    (hN12 : ∀ x ∈ (Q.neighborFinset t1 \ {t0, t2}) ∩ (Q.neighborFinset t2 \ {t0, t1}),
      ep t1 x = ep t1 t0 ∧ ep t2 x ≠ ep t2 t0 ∧ ep t2 x ≠ ep t2 t1 ∧ ep x t1 = ep x t2) :
    38 ≤ m := by
  classical
  let C3 : Finset (Fin m) := {t0, t1, t2}
  let N0 : Finset (Fin m) := Q.neighborFinset t0 \ {t1, t2}
  let N1 : Finset (Fin m) := Q.neighborFinset t1 \ {t0, t2}
  let N2 : Finset (Fin m) := Q.neighborFinset t2 \ {t0, t1}
  let M0 : Finset (Fin m) := N1 ∪ N2
  have h01 : t0 ≠ t1 := Q.ne_of_adj e01
  have h02 : t0 ≠ t2 := Q.ne_of_adj e02
  have h12 : t1 ≠ t2 := Q.ne_of_adj e12
  have hc3_0 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch e01 e12 e02.symm
  rw [if_neg (not_not.mpr hns0.symm)] at hc3_0
  have hsw1 : ep t1 t0 ≠ ep t1 t2 := by
    intro h; rw [if_neg (not_not.mpr h)] at hc3_0; split_ifs at hc3_0 <;> omega
  have hsw2 : ep t2 t1 ≠ ep t2 t0 := by
    intro h; rw [if_neg (not_not.mpr h), if_pos hsw1] at hc3_0; omega
  have hC3_card : C3.card = 3 := by
    simp only [C3]
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hN0_card : N0.card = 4 := by
    have hsub : ({t1, t2} : Finset (Fin m)) ⊆ Q.neighborFinset t0 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e01
      · exact (Q.mem_neighborFinset _ _).mpr e02
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t0, card_pair h12]
  have hN1_card : N1.card = 4 := by
    have hsub : ({t0, t2} : Finset (Fin m)) ⊆ Q.neighborFinset t1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e01.symm
      · exact (Q.mem_neighborFinset _ _).mpr e12
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t1, card_pair h02]
  have hN2_card : N2.card = 4 := by
    have hsub : ({t0, t1} : Finset (Fin m)) ⊆ Q.neighborFinset t2 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Q.mem_neighborFinset _ _).mpr e02.symm
      · exact (Q.mem_neighborFinset _ _).mpr e12.symm
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hQ_deg t2, card_pair h01]
  have hiso_t0 : ∀ a ∈ N0, ¬ Q.Adj t1 a ∧ ¬ Q.Adj t2 a := by
    intro a ha
    have e0a : Q.Adj t0 a := (Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp ha).1
    have ha1 : a ≠ t1 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    have ha2 : a ≠ t2 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    exact ⟨same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
        e01 e02 e12 hns0 e0a ha1 ha2,
      same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
        e02 e01 e12.symm hns0.symm e0a ha2 ha1⟩
  have hep_N0 : ∀ a ∈ N0, ep t0 a ≠ ep t0 t1 ∧ ep t0 a ≠ ep t0 t2 := by
    intro a ha
    have e0a : Q.Adj t0 a := (Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp ha).1
    have ha1 : a ≠ t1 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    have ha2 : a ≠ t2 := fun h => (mem_sdiff.mp ha).2 (by simp [h])
    have h := ep_ne_of_two_other_nbrs U Q q hU_deg ep hep_q hep_adj
      e01 e02 e0a h12 ha1.symm ha2.symm hns0
    exact ⟨h, by rwa [← hns0]⟩
  have hC3_N0 : Disjoint C3 N0 := by
    rw [Finset.disjoint_left]; intro x hx hx0
    simp only [C3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Q.loopless.irrefl _ ((Q.mem_neighborFinset _ _).mp (mem_sdiff.mp hx0).1)
    · exact (mem_sdiff.mp hx0).2 (by simp)
    · exact (mem_sdiff.mp hx0).2 (by simp)
  have hC3_M0 : Disjoint C3 M0 := by
    rw [Finset.disjoint_left]; intro x hx hxM
    simp only [M0, mem_union] at hxM
    simp only [C3, mem_insert, mem_singleton] at hx
    rcases hxM with hx1 | hx2
    · rcases hx with rfl | rfl | rfl
      · exact (mem_sdiff.mp hx1).2 (by simp)
      · exact Q.loopless.irrefl _ ((Q.mem_neighborFinset _ _).mp (mem_sdiff.mp hx1).1)
      · exact (mem_sdiff.mp hx1).2 (by simp)
    · rcases hx with rfl | rfl | rfl
      · exact (mem_sdiff.mp hx2).2 (by simp)
      · exact (mem_sdiff.mp hx2).2 (by simp)
      · exact Q.loopless.irrefl _ ((Q.mem_neighborFinset _ _).mp (mem_sdiff.mp hx2).1)
  have hN0_M0 : Disjoint N0 M0 := by
    rw [Finset.disjoint_left]; intro a ha haM
    simp only [M0, mem_union] at haM
    rcases haM with ha1 | ha2
    · exact (hiso_t0 a ha).1 ((Q.mem_neighborFinset t1 a).mp (mem_sdiff.mp ha1).1)
    · exact (hiso_t0 a ha).2 ((Q.mem_neighborFinset t2 a).mp (mem_sdiff.mp ha2).1)
  obtain ⟨M12, hM12_card, hM12_disj, hM12_nbr⟩ :=
    exists_M12_of_same_port_c3 H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg hH_of_T hH_of_U hno8
      ep hep_q hep_adj hswitch e01 e02 e12 hns0
  obtain ⟨b0, b1, b2, b3, hN1_eq, hnd1, ep_b0, ep_b1, ep_b23, ep_b2_ne0, ep_b2_ne2⟩ :=
    exists_port_decomp_diff U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj e01.symm e12 hsw1
  have hN1_eq' : N1 = {b0, b1, b2, b3} := hN1_eq
  have hb_nd : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
    exact ⟨hnd1.1.1, hnd1.1.2.1, hnd1.1.2.2, hnd1.2.1.1, hnd1.2.1.2, hnd1.2.2.1⟩
  have hb_mem : b0 ∈ N1 ∧ b1 ∈ N1 ∧ b2 ∈ N1 ∧ b3 ∈ N1 := by
    rw [hN1_eq']; simp
  have hb_adj : Q.Adj t1 b0 ∧ Q.Adj t1 b1 ∧ Q.Adj t1 b2 ∧ Q.Adj t1 b3 :=
    ⟨(Q.mem_neighborFinset t1 b0).mp (mem_sdiff.mp hb_mem.1).1,
     (Q.mem_neighborFinset t1 b1).mp (mem_sdiff.mp hb_mem.2.1).1,
     (Q.mem_neighborFinset t1 b2).mp (mem_sdiff.mp hb_mem.2.2.1).1,
     (Q.mem_neighborFinset t1 b3).mp (mem_sdiff.mp hb_mem.2.2.2).1⟩
  have hN12_sub : N1 ∩ N2 ⊆ {b0} := by
    intro x hx
    have hx1 := (mem_inter.mp hx).1
    have hxe0 := (hN12 x hx).1
    change x ∈ Q.neighborFinset t1 \ {t0, t2} at hx1
    rw [hN1_eq] at hx1
    simp only [mem_insert, mem_singleton] at hx1 ⊢
    rcases hx1 with rfl | rfl | rfl | rfl
    · rfl
    · exact (hsw1 (hxe0.symm.trans ep_b1)).elim
    · exact (ep_b2_ne0 hxe0).elim
    · exact (ep_b2_ne0 (ep_b23.trans hxe0)).elim
  have hM0_card_ge7 : 7 ≤ M0.card := by
    have hu := card_union_add_card_inter N1 N2
    change M0.card + (N1 ∩ N2).card = N1.card + N2.card at hu
    have hle : (N1 ∩ N2).card ≤ 1 := (card_le_card hN12_sub).trans (by simp)
    omega
  let B : Finset (Fin m) := {b0, b2, b3}
  let S : Fin m → Finset (Fin m) := fun b =>
    (Q.neighborFinset b).filter fun w => ep b w ≠ ep b t1
  let U3 : Finset (Fin m) := B.biUnion S
  let L3 : Finset (Fin m) := U3 \ N1
  have hB_card : B.card = 3 := by
    simp only [B]
    rw [card_insert_of_notMem (by simp [hb_nd.2.1, hb_nd.2.2.1]), card_pair hb_nd.2.2.2.2.2]
  have hB_sub_N1 : B ⊆ N1 := by
    intro b hb
    simp only [B, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact hb_mem.1
    · exact hb_mem.2.2.1
    · exact hb_mem.2.2.2
  have hB_ne_t2 : ∀ b ∈ B, ep t1 b ≠ ep t1 t2 := by
    intro b hb
    simp only [B, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · rw [ep_b0]; exact hsw1
    · exact ep_b2_ne2
    · rw [← ep_b23]; exact ep_b2_ne2
  have hS_disj : ∀ x1 ∈ B, ∀ x2 ∈ B, x1 ≠ x2 → Disjoint (S x1) (S x2) := by
    intro x1 hx1 x2 hx2 hne
    exact switch_nbrs_disjoint H U Q q hH_of_U ep hep_q hep_adj hswitch
      ((Q.mem_neighborFinset t1 x1).mp (mem_sdiff.mp (hB_sub_N1 hx1)).1)
      ((Q.mem_neighborFinset t1 x2).mp (mem_sdiff.mp (hB_sub_N1 hx2)).1) hne
  have hU3_card : U3.card = 12 := by
    rw [card_biUnion hS_disj]
    have hterm : ∀ b ∈ B, (S b).card = 4 := fun b hb =>
      card_switch_nbrs_eq_four U Q q hfiber_card hQ_deg hU_deg ep hep_q hep_adj
        ((Q.mem_neighborFinset t1 b).mp (mem_sdiff.mp (hB_sub_N1 hb)).1).symm
    rw [sum_congr rfl hterm, sum_const, hB_card, smul_eq_mul]
  have hL3_disj_base : Disjoint L3 (C3 ∪ N0 ∪ M0) := by
    rw [Finset.disjoint_left]
    intro w hwL hwBad
    have hwU3 := (mem_sdiff.mp hwL).1
    have hw_not_N1 := (mem_sdiff.mp hwL).2
    obtain ⟨b, hbB, hwbS⟩ := mem_biUnion.mp hwU3
    have hbN1 : b ∈ N1 := hB_sub_N1 hbB
    have e1b : Q.Adj t1 b := (Q.mem_neighborFinset t1 b).mp (mem_sdiff.mp hbN1).1
    have ebw : Q.Adj b w := (Q.mem_neighborFinset b w).mp (mem_filter.mp hwbS).1
    have hsw_b : ep b w ≠ ep b t1 := (mem_filter.mp hwbS).2
    simp only [M0, mem_union] at hwBad
    rcases hwBad with (hwC3 | hwN0) | (hwN1 | hwN2)
    · simp only [C3, mem_insert, mem_singleton] at hwC3
      rcases hwC3 with rfl | rfl | rfl
      · have hbN0 : b ∈ N0 := mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ b).mpr ebw.symm, by
          intro h; exact Finset.disjoint_right.mp hC3_M0 (mem_union_left N2 hbN1) (by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> simp [C3])⟩
        exact Finset.disjoint_left.mp hN0_M0 hbN0 (mem_union_left N2 hbN1)
      · exact hsw_b rfl
      · have hbN2 : b ∈ N2 := mem_sdiff.mpr ⟨(Q.mem_neighborFinset _ b).mpr ebw.symm, by
          intro h; exact Finset.disjoint_right.mp hC3_M0 (mem_union_left N2 hbN1) (by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> simp [C3])⟩
        exact hsw_b (hN12 b (mem_inter.mpr ⟨hbN1, hbN2⟩)).2.2.2.symm
    · have e0w : Q.Adj t0 w := (Q.mem_neighborFinset t0 w).mp (mem_sdiff.mp hwN0).1
      have ht0b : t0 ≠ b := fun h => (mem_sdiff.mp hbN1).2 (by simp [h.symm])
      have ht1w : t1 ≠ w := fun h => (mem_sdiff.mp hwN0).2 (by simp [h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e01 e1b ebw e0w.symm ht0b ht1w
      rw [if_pos (hep_N0 w hwN0).1, if_pos hsw_b.symm] at hc4
      omega
    · exact hw_not_N1 hwN1
    · have e2w : Q.Adj t2 w := (Q.mem_neighborFinset t2 w).mp (mem_sdiff.mp hwN2).1
      have ht1w : t1 ≠ w := fun h => (mem_sdiff.mp hwN2).2 (by simp [h.symm])
      have ht2b : t2 ≠ b := fun h => (mem_sdiff.mp hbN1).2 (by simp [h.symm])
      have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
        e12 e2w ebw.symm e1b.symm ht1w ht2b
      rw [if_pos (hB_ne_t2 b hbB), if_pos hsw_b] at hc4
      omega
  have hL3_disj_M12 : Disjoint L3 M12 := by
    rw [Finset.disjoint_left]
    intro w hwL hwM12
    have hw_not_base : w ∉ C3 ∪ N0 ∪ M0 := Finset.disjoint_left.mp hL3_disj_base hwL
    obtain ⟨b, hbB, hwbS⟩ := mem_biUnion.mp (mem_sdiff.mp hwL).1
    obtain ⟨a, haN0, haw⟩ := hM12_nbr w hwM12
    have hbN1 : b ∈ N1 := hB_sub_N1 hbB
    have e1b : Q.Adj t1 b := (Q.mem_neighborFinset t1 b).mp (mem_sdiff.mp hbN1).1
    have ebw : Q.Adj b w := (Q.mem_neighborFinset b w).mp (mem_filter.mp hwbS).1
    have hsw_b : ep b w ≠ ep b t1 := (mem_filter.mp hwbS).2
    have e0a : Q.Adj t0 a := (Q.mem_neighborFinset t0 a).mp (mem_sdiff.mp haN0).1
    have ht0b : t0 ≠ b := fun h => (mem_sdiff.mp hbN1).2 (by simp [h.symm])
    have ht1b : t1 ≠ b := Q.ne_of_adj e1b
    have ht2b : t2 ≠ b := fun h => (mem_sdiff.mp hbN1).2 (by simp [h.symm])
    have ht0a : t0 ≠ a := Q.ne_of_adj e0a
    have ht1a : t1 ≠ a := fun h => (mem_sdiff.mp haN0).2 (by simp [h.symm])
    have ht2a : t2 ≠ a := fun h => (mem_sdiff.mp haN0).2 (by simp [h.symm])
    have hba : b ≠ a := fun h => Finset.disjoint_left.mp hN0_M0 haN0 (h ▸ mem_union_left N2 hbN1)
    have ht0w : t0 ≠ w := fun h => hw_not_base (by simp [C3, h.symm])
    have ht1w : t1 ≠ w := fun h => hw_not_base (by simp [C3, h.symm])
    have ht2w : t2 ≠ w := fun h => hw_not_base (by simp [C3, h.symm])
    have hnd5 : ([t0, t1, b, w, a] : List (Fin m)).Nodup := by
      simp [h01, ht0b, ht0w, ht0a, ht1b, ht1w, ht1a, Q.ne_of_adj ebw, hba, (Q.ne_of_adj haw).symm]
    have hnd6 : ([t0, t2, t1, b, w, a] : List (Fin m)).Nodup := by
      simp [h02, h01, ht0b, ht0w, ht0a, h12.symm, ht2b, ht2w, ht2a,
        ht1b, ht1w, ht1a, Q.ne_of_adj ebw, hba, (Q.ne_of_adj haw).symm]
    have hc5 := switch_c5_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e01 e1b ebw haw.symm e0a.symm hnd5
    have hc6 := switch_c6_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
      e02 e12.symm e1b ebw haw.symm e0a.symm hnd6
    rw [if_pos (hep_N0 a haN0).1, if_pos hsw_b.symm] at hc5
    rw [if_pos (hep_N0 a haN0).2, if_pos hsw2.symm, if_pos (hB_ne_t2 b hbB).symm,
      if_pos hsw_b.symm] at hc6
    split_ifs at hc5 hc6 <;> omega
  have hno_b0_b1 : ¬ Q.Adj b0 b1 := by
    intro eb01
    have ht0b0 : t0 ≠ b0 := fun h => (mem_sdiff.mp hb_mem.1).2 (by simp [h.symm])
    have ht2b1 : t2 ≠ b1 := fun h => (mem_sdiff.mp hb_mem.2.1).2 (by simp [h.symm])
    exact no_two_disjoint_switch_c3 H T U Q q hq_eq_iff hH_of_T hH_of_U hno8
      ep hep_q hep_adj hswitch
      e01.symm e12 e02 hb_adj.1 hb_adj.2.1 eb01 ep_b0.symm ep_b1.symm hsw1 ht0b0 ht2b1
  have hcap_eq : (U3 ∩ N1).card =
      (S b0 ∩ N1).card + (S b2 ∩ N1).card + (S b3 ∩ N1).card := by
    have hun : U3 ∩ N1 = B.biUnion fun b => S b ∩ N1 := by
      ext w; simp [U3, mem_inter, mem_biUnion, and_comm, and_left_comm]
    rw [hun, card_biUnion (fun x1 hx1 x2 hx2 hne =>
      Disjoint.mono inter_subset_left inter_subset_left (hS_disj x1 hx1 x2 hx2 hne))]
    simp only [B]
    rw [sum_insert (by simp [hb_nd.2.1, hb_nd.2.2.1]), sum_pair hb_nd.2.2.2.2.2]
    omega
  have hL3_plus_M0 : 17 ≤ M0.card + L3.card := by
    have hL3_eq : L3.card + (U3 ∩ N1).card = 12 := by
      have h := card_sdiff_add_card_inter U3 N1
      change L3.card + (U3 ∩ N1).card = U3.card at h
      omega
    by_cases h23 : Q.Adj b2 b3
    ·
      have hno_20 : ¬ Q.Adj b2 b0 :=
        same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
          hb_adj.2.2.1 hb_adj.2.2.2 h23 ep_b23 hb_adj.1 hb_nd.2.1 hb_nd.2.2.1
      have hno_21 : ¬ Q.Adj b2 b1 :=
        same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
          hb_adj.2.2.1 hb_adj.2.2.2 h23 ep_b23 hb_adj.2.1 hb_nd.2.2.2.1 hb_nd.2.2.2.2.1
      have hno_30 : ¬ Q.Adj b3 b0 :=
        same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
          hb_adj.2.2.2 hb_adj.2.2.1 h23.symm ep_b23.symm hb_adj.1 hb_nd.2.2.1 hb_nd.2.1
      have hno_31 : ¬ Q.Adj b3 b1 :=
        same_port_edge_isolation H U Q q hU_deg hH_of_U ep hep_q hep_adj hswitch
          hb_adj.2.2.2 hb_adj.2.2.1 h23.symm ep_b23.symm hb_adj.2.1 hb_nd.2.2.2.2.1 hb_nd.2.2.2.1
      have hc0 : (S b0 ∩ N1).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        have e0w : Q.Adj b0 w := (Q.mem_neighborFinset b0 w).mp (mem_filter.mp (mem_inter.mp hw).1).1
        have hwN1 : w ∈ N1 := (mem_inter.mp hw).2
        rw [hN1_eq'] at hwN1
        simp only [mem_insert, mem_singleton] at hwN1
        rcases hwN1 with rfl | rfl | rfl | rfl
        · exact Q.loopless.irrefl _ e0w
        · exact hno_b0_b1 e0w
        · exact hno_20 e0w.symm
        · exact hno_30 e0w.symm
      have hc2 : (S b2 ∩ N1).card ≤ 1 := by
        have hsub : S b2 ∩ N1 ⊆ {b3} := by
          intro w hw
          have e2w : Q.Adj b2 w := (Q.mem_neighborFinset b2 w).mp (mem_filter.mp (mem_inter.mp hw).1).1
          have hwN1 : w ∈ N1 := (mem_inter.mp hw).2
          rw [hN1_eq'] at hwN1
          simp only [mem_insert, mem_singleton] at hwN1 ⊢
          rcases hwN1 with rfl | rfl | rfl | rfl
          · exact (hno_20 e2w).elim
          · exact (hno_21 e2w).elim
          · exact (Q.loopless.irrefl _ e2w).elim
          · rfl
        exact (card_le_card hsub).trans (by simp)
      have hc3 : (S b3 ∩ N1).card ≤ 1 := by
        have hsub : S b3 ∩ N1 ⊆ {b2} := by
          intro w hw
          have e3w : Q.Adj b3 w := (Q.mem_neighborFinset b3 w).mp (mem_filter.mp (mem_inter.mp hw).1).1
          have hwN1 : w ∈ N1 := (mem_inter.mp hw).2
          rw [hN1_eq'] at hwN1
          simp only [mem_insert, mem_singleton] at hwN1 ⊢
          rcases hwN1 with rfl | rfl | rfl | rfl
          · exact (hno_30 e3w).elim
          · exact (hno_31 e3w).elim
          · rfl
          · exact (Q.loopless.irrefl _ e3w).elim
        exact (card_le_card hsub).trans (by simp)
      omega
    ·
      have hexp : ∀ x : Fin m, (S x ∩ N1).card =
          (if b0 ∈ S x then 1 else 0) + (if b1 ∈ S x then 1 else 0) +
          (if b2 ∈ S x then 1 else 0) + (if b3 ∈ S x then 1 else 0) := by
        intro x
        have hfilt : S x ∩ N1 = N1.filter (fun w => w ∈ S x) := by
          ext w; simp [mem_inter, mem_filter, and_comm]
        rw [hfilt, Finset.card_filter]
        change ∑ w ∈ Q.neighborFinset t1 \ {t0, t2}, (if w ∈ S x then 1 else 0) = _
        rw [hN1_eq, sum_insert (by simp [hb_nd.1, hb_nd.2.1, hb_nd.2.2.1]),
          sum_insert (by simp [hb_nd.2.2.2.1, hb_nd.2.2.2.2.1]),
          sum_pair hb_nd.2.2.2.2.2]
        omega
      have hna : ∀ x y : Fin m, ¬ Q.Adj x y → y ∉ S x := fun x y hxy hmem =>
        hxy ((Q.mem_neighborFinset x y).mp (mem_filter.mp hmem).1)
      have hcap_sum : (U3 ∩ N1).card =
          ((if b2 ∈ S b0 then 1 else 0) + (if b0 ∈ S b2 then 1 else 0)) +
          ((if b3 ∈ S b0 then 1 else 0) + (if b0 ∈ S b3 then 1 else 0)) +
          ((if b1 ∈ S b2 then 1 else 0) + (if b1 ∈ S b3 then 1 else 0)) := by
        rw [hcap_eq, hexp b0, hexp b2, hexp b3,
          if_neg (hna b0 b0 (Q.loopless.irrefl _)), if_neg (hna b0 b1 hno_b0_b1),
          if_neg (hna b2 b2 (Q.loopless.irrefl _)), if_neg (hna b2 b3 h23),
          if_neg (hna b3 b2 (fun h => h23 h.symm)), if_neg (hna b3 b3 (Q.loopless.irrefl _))]
        omega
      have hp02 := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
        hb_adj.1 hb_adj.2.2.1 (by rw [ep_b0]; exact ep_b2_ne0.symm)
      have hp03 := switch_pair_sum_eq_adj H U Q q hH_of_U ep hep_q hep_adj hswitch
        hb_adj.1 hb_adj.2.2.2 (by rw [ep_b0, ← ep_b23]; exact ep_b2_ne0.symm)
      change (if b2 ∈ S b0 then 1 else 0) + (if b0 ∈ S b2 then 1 else 0) = _ at hp02
      change (if b3 ∈ S b0 then 1 else 0) + (if b0 ∈ S b3 then 1 else 0) = _ at hp03
      have hb1_le1 : (if b1 ∈ S b2 then 1 else 0) + (if b1 ∈ S b3 then 1 else 0) ≤ 1 := by
        by_contra hgt
        have h1 : b1 ∈ S b2 := by by_contra hn; rw [if_neg hn] at hgt; split_ifs at hgt <;> omega
        have h2 : b1 ∈ S b3 := by by_contra hn; rw [if_pos h1, if_neg hn] at hgt; omega
        have hb2B : b2 ∈ B := by simp [B]
        have hb3B : b3 ∈ B := by simp [B]
        exact Finset.disjoint_left.mp (hS_disj b2 hb2B b3 hb3B hb_nd.2.2.2.2.2) h1 h2
      by_cases hb0N2 : b0 ∈ N2
      ·
        have e2b0 : Q.Adj t2 b0 := (Q.mem_neighborFinset t2 b0).mp (mem_sdiff.mp hb0N2).1
        have hne_t2b0 : ep t2 b0 ≠ ep t2 t1 := (hN12 b0 (mem_inter.mpr ⟨hb_mem.1, hb0N2⟩)).2.2.1
        have hno_02 : ¬ Q.Adj b0 b2 := by
          intro e02'
          have ht1b0 : t1 ≠ b0 := Q.ne_of_adj hb_adj.1
          have ht2b2 : t2 ≠ b2 := fun h => (mem_sdiff.mp hb_mem.2.2.1).2 (by simp [h.symm])
          have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
            e12 e2b0 e02' hb_adj.2.2.1.symm ht1b0 ht2b2
          rw [if_pos ep_b2_ne2, if_pos hne_t2b0.symm] at hc4
          omega
        have hno_03 : ¬ Q.Adj b0 b3 := by
          intro e03'
          have ht1b0 : t1 ≠ b0 := Q.ne_of_adj hb_adj.1
          have ht2b3 : t2 ≠ b3 := fun h => (mem_sdiff.mp hb_mem.2.2.2).2 (by simp [h.symm])
          have hc4 := switch_c4_ep H U Q q hH_of_U ep hep_q hep_adj hswitch
            e12 e2b0 e03' hb_adj.2.2.2.symm ht1b0 ht2b3
          rw [if_pos (ep_b23 ▸ ep_b2_ne2), if_pos hne_t2b0.symm] at hc4
          omega
        rw [if_neg hno_02] at hp02
        rw [if_neg hno_03] at hp03
        omega
      ·
        have hM0_card8 : M0.card = 8 := by
          have hemp : N1 ∩ N2 = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro x hx
            have hxb0 : x = b0 := mem_singleton.mp (hN12_sub hx)
            exact hb0N2 (hxb0 ▸ (mem_inter.mp hx).2)
          have hu := card_union_add_card_inter N1 N2
          change M0.card + (N1 ∩ N2).card = N1.card + N2.card at hu
          rw [hemp, card_empty, hN1_card, hN2_card] at hu
          omega
        have hp02_le : (if b2 ∈ S b0 then 1 else 0) + (if b0 ∈ S b2 then 1 else 0) ≤ 1 := by
          rw [hp02]; split_ifs <;> omega
        have hp03_le : (if b3 ∈ S b0 then 1 else 0) + (if b0 ∈ S b3 then 1 else 0) ≤ 1 := by
          rw [hp03]; split_ifs <;> omega
        omega
  have hbase_disj : Disjoint (C3 ∪ N0) M0 := Finset.disjoint_union_left.mpr ⟨hC3_M0, hN0_M0⟩
  have hdisj_L3 : Disjoint ((C3 ∪ N0 ∪ M0) ∪ M12) L3 :=
    Finset.disjoint_union_left.mpr ⟨hL3_disj_base.symm, hL3_disj_M12.symm⟩
  have hle : (((C3 ∪ N0 ∪ M0) ∪ M12) ∪ L3).card ≤ m := by
    simpa [Fintype.card_fin] using card_le_univ (((C3 ∪ N0 ∪ M0) ∪ M12) ∪ L3)
  rw [card_union_of_disjoint hdisj_L3, card_union_of_disjoint hM12_disj.symm,
    card_union_of_disjoint hbase_disj, card_union_of_disjoint hC3_N0,
    hC3_card, hN0_card] at hle
  omega
private lemma thirty_eight_of_c3_oriented
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {t0 t1 t2 : Fin m}
    (e01 : Q.Adj t0 t1) (e02 : Q.Adj t0 t2) (e12 : Q.Adj t1 t2)
    (hns0 : ep t0 t1 = ep t0 t2) :
    38 ≤ m := by
  classical
  let N1 := Q.neighborFinset t1 \ {t0, t2}
  let N2 := Q.neighborFinset t2 \ {t0, t1}
  obtain ⟨hchar, hcard_le1⟩ := diamond_inter_card_le_one H U Q q hU_deg hH_of_U ep hep_q hep_adj
    hswitch e01 e02 e12 hns0
  change (N1 ∩ N2).card ≤ 1 at hcard_le1
  by_cases hemp : (N1 ∩ N2).Nonempty
  · obtain ⟨x0, hx0⟩ := hemp
    have huniq : ∀ x ∈ N1 ∩ N2, x = x0 := by
      intro x hx
      by_contra hne
      have hpair : ({x, x0} : Finset (Fin m)) ⊆ N1 ∩ N2 := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have h2 := card_le_card hpair
      rw [card_pair hne] at h2
      omega
    obtain ⟨hx_eq, hx12, hx21, hcases⟩ := hchar x0 hx0
    rcases hcases with ⟨hx10, hx20⟩ | ⟨hx10, hx20⟩
    · refine thirty_eight_of_c3_oriented_diamond H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
        hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch e01 e02 e12 hns0 ?_
      intro x hx
      rw [huniq x hx]
      exact ⟨hx10, hx20, hx21, hx_eq⟩
    · refine thirty_eight_of_c3_oriented_diamond H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
        hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch e02 e01 e12.symm hns0.symm ?_
      intro x hx
      have hx' : x ∈ N1 ∩ N2 := mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
      rw [huniq x hx']
      exact ⟨hx20, hx10, hx12, hx_eq.symm⟩
  · refine thirty_eight_of_c3_oriented_diamond H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
      hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch e01 e02 e12 hns0 ?_
    intro x hx
    exact (hemp ⟨x, hx⟩).elim
private lemma thirty_eight_of_has_c3
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hfiber_card : ∀ i : Fin m, (univ.filter fun x : W => q x = i).card = 3)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (ep : Fin m → Fin m → W)
    (hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i)
    (hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i))
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4))
    {a b c : Fin m}
    (eab : Q.Adj a b) (ebc : Q.Adj b c) (eca : Q.Adj c a) :
    38 ≤ m := by
  have hc3 := switch_c3_ep H U Q q hH_of_U ep hep_q hep_adj hswitch eab ebc eca
  by_cases ha : ep a c = ep a b
  · exact thirty_eight_of_c3_oriented H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
      hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch eab eca.symm ebc ha.symm
  · by_cases hb : ep b a = ep b c
    · exact thirty_eight_of_c3_oriented H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
        hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch ebc eab.symm eca hb.symm
    · have hc : ep c b = ep c a := by
        by_contra hne
        rw [if_pos ha, if_pos hb, if_pos hne] at hc3
        omega
      exact thirty_eight_of_c3_oriented H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
        hH_of_T hH_of_U hno8 ep hep_q hep_adj hswitch eca ebc.symm eab hc.symm
theorem thirty_eight_of_quotient_c5
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T U : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj]
    {m : ℕ} (Q : SimpleGraph (Fin m)) [DecidableRel Q.Adj]
    (q : W → Fin m)
    (hm_pos : 0 < m)
    (hfiber_card : ∀ i : Fin m, (Finset.univ.filter fun x : W => q x = i).card = 3)
    (hq_eq_iff : ∀ u v : W, q u = q v ↔ u = v ∨ T.Adj u v)
    (hQ_deg : ∀ i : Fin m, Q.degree i = 6)
    (hQ_uniq_U : ∀ i j : Fin m, Q.Adj i j → ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2)
    (hU_deg : ∀ v : W, U.degree v = 2)
    (hH_of_T : ∀ u v : W, T.Adj u v → H.Adj u v)
    (hH_of_U : ∀ u v : W, U.Adj u v → H.Adj u v)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (hswitch : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (∀ L : ℕ, r + s ≤ L → L ≤ r + 2 * s → SimpleGraph.cycleGraph L ⊑ H) ∧
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) ∧
        (r = 8 → s = 1 ∨ s = 2 ∨ s = 3)) :
    38 ≤ m := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hneW : (Finset.univ.filter fun x : W => q x = ⟨0, hm_pos⟩).Nonempty := by
    rw [← Finset.card_pos, hfiber_card]
    omega
  obtain ⟨w0, _⟩ := hneW
  let ep : Fin m → Fin m → W := fun i j =>
    if h : Q.Adj i j then (Classical.choose (hQ_uniq_U i j h)).1 else w0
  have hep_spec : ∀ i j : Fin m, (h : Q.Adj i j) →
      q (ep i j) = i ∧ q (ep j i) = j ∧ U.Adj (ep i j) (ep j i) := by
    intro i j h
    have h1 := Classical.choose_spec (hQ_uniq_U i j h)
    have h2 := Classical.choose_spec (hQ_uniq_U j i h.symm)
    let p := Classical.choose (hQ_uniq_U i j h)
    let p' := Classical.choose (hQ_uniq_U j i h.symm)
    have hswap : (p.2, p.1) = p' := h2.2 (p.2, p.1) ⟨h1.1.2.1, h1.1.1, h1.1.2.2.symm⟩
    have hep1 : ep i j = p.1 := dif_pos h
    have hep2 : ep j i = p.2 := by
      have : ep j i = p'.1 := dif_pos h.symm
      rw [this, ← hswap]
    rw [hep1, hep2]
    exact h1.1
  have hep_q : ∀ i j : Fin m, Q.Adj i j → q (ep i j) = i := fun i j h => (hep_spec i j h).1
  have hep_adj : ∀ i j : Fin m, Q.Adj i j → U.Adj (ep i j) (ep j i) :=
    fun i j h => (hep_spec i j h).2.2
  have hsw : ∀ (r : ℕ) (_ : 3 ≤ r) (f : Fin r → Fin m), Function.Injective f →
      ∀ (x y : Fin r → W),
        (∀ i : Fin r, q (x i) = f i) →
        (∀ i : Fin r, q (y i) = f i) →
        (∀ i : Fin r, H.Adj (y i) (x ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
        let s := (Finset.univ.filter (fun i : Fin r => x i ≠ y i)).card
        (r = 3 → s = 2) ∧
        (r = 4 → s = 1) ∧
        (r = 5 → s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) ∧
        (r = 6 → s = 0 ∨ s = 3 ∨ s = 4) ∧
        (r = 7 → s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) := by
    intro r hr f hf x y hqx hqy hnext
    have hs := hswitch r hr f hf x y hqx hqy hnext
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  by_cases htri : ∀ a b c : Fin m, Q.Adj a b → Q.Adj b c → ¬ Q.Adj c a
  · by_cases hc4 : ∀ a x b y : Fin m, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y
    ·
      have h45 := W2SixRegC6Deficit.forty_five_of_six_regular_girth5_c6_switch
        Q hQ_deg htri hc4 ep
        (fun v x => card_filter_ep_le_two U Q q hU_deg ep hep_q hep_adj v x)
        (fun f hf hadj => c6_ns_ge_two H U Q q hH_of_U ep hep_q hep_adj hsw f hf hadj)
      rw [Fintype.card_fin] at h45
      omega
    ·
      push Not at hc4
      obtain ⟨t0, t1, t2, t3, e01, e12, e23, e30, h02, h13⟩ := hc4
      exact thirty_eight_of_c3_free_has_c4 H U Q q hfiber_card hQ_deg hU_deg hH_of_U
        ep hep_q hep_adj hsw htri e01 e12 e23 e30 h02 h13
  ·
    push Not at htri
    obtain ⟨a, b, c, eab, ebc, eca⟩ := htri
    exact thirty_eight_of_has_c3 H T U Q q hfiber_card hq_eq_iff hQ_deg hU_deg
      hH_of_T hH_of_U hno8 ep hep_q hep_adj hsw eab ebc eca
end W2QuarticC5OrderH1Upgrade

namespace W2QuarticC5TriOrder
open SimpleGraph Finset
private lemma fin8_sub_eq_one_imp (i j : Fin 8) (h : (i - j).val = 1) : i = j + 1 := by
  revert i j h
  decide
private lemma cycle8_of_adj {W : Type*} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 v5 v6 v7 : W}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0) :
    SimpleGraph.cycleGraph 8 ⊑ H := by
  let L : List W := [v0, v1, v2, v3, v4, v5, v6, v7]
  have hlen : L.length = 8 := rfl
  let f : Fin 8 → W := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hstep : ∀ i : Fin 8, H.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e67
    · exact e70
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj'] at hij
  rcases hij with h | h
  · rw [fin8_sub_eq_one_imp i j h]
    exact (hstep j).symm
  · rw [fin8_sub_eq_one_imp j i h]
    exact hstep i
private lemma double_count_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (X Y : Finset W) :
    ∑ x ∈ X, (H.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (H.neighborFinset y ∩ X).card := by
  have hL : ∑ x ∈ X, (H.neighborFinset x ∩ Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if H.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hxy, hy⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨hxy, hy⟩⟩
  have hR : ∑ y ∈ Y, (H.neighborFinset y ∩ X).card =
      ∑ y ∈ Y, ∑ x ∈ X, if H.Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [mem_inter, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hyx, hx⟩ => ⟨hx, hyx.symm⟩, fun ⟨hx, hxy⟩ => ⟨hxy.symm, hx⟩⟩
  rw [hL, hR, Finset.sum_comm]
private lemma master_multiport_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M S1 L3 : Finset W)
    (hMS : Disjoint M S1)
    (hM_deg : ∀ w ∈ M,
      (H.neighborFinset w ∩ (M ∪ S1)).card + (H.neighborFinset w ∩ L3).card = 2)
    (hS_deg : ∀ u ∈ S1,
      (H.neighborFinset u ∩ (M ∪ S1)).card + (H.neighborFinset u ∩ L3).card = 3)
    (hdeg2 : ∀ u ∈ M ∪ S1 ∪ L3, (H.neighborFinset u ∩ (M ∪ S1)).card ≤ 2)
    (hmrule : ∀ u ∈ M ∪ S1 ∪ L3, ∀ w ∈ M, H.Adj u w →
      (H.neighborFinset u ∩ (M ∪ S1)).card ≤ 1) :
    2 * M.card + S1.card ≤ 2 * L3.card := by
  classical
  have hinter_split : ∀ u : W,
      (H.neighborFinset u ∩ (M ∪ S1)).card =
        (H.neighborFinset u ∩ M).card + (H.neighborFinset u ∩ S1).card := by
    intro u
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint (hMS.mono Finset.inter_subset_right Finset.inter_subset_right)
  let M_mm : Finset W := M.filter (fun w => ∃ w' ∈ M, H.Adj w w')
  let M_rem : Finset W := M \ M_mm
  have hM_part : M_mm.card + M_rem.card = M.card := by
    simpa [M_rem, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ w' ∈ M, H.Adj w w') M)
  have hMmm_M : ∀ w ∈ M_mm, (H.neighborFinset w ∩ M).card = 1 := by
    intro w hw
    obtain ⟨hwM, w', hw'M, hww'⟩ := mem_filter.mp hw
    have hle1 := hmrule w (mem_union_left _ (mem_union_left _ hwM)) w' hw'M hww'
    have hge1 : 1 ≤ (H.neighborFinset w ∩ M).card :=
      Finset.card_pos.mpr ⟨w', mem_inter.mpr ⟨(H.mem_neighborFinset w w').mpr hww', hw'M⟩⟩
    have hsp := hinter_split w
    omega
  have hMmm_S : ∀ w ∈ M_mm, (H.neighborFinset w ∩ S1).card = 0 := by
    intro w hw
    obtain ⟨hwM, w', hw'M, hww'⟩ := mem_filter.mp hw
    have hle1 := hmrule w (mem_union_left _ (mem_union_left _ hwM)) w' hw'M hww'
    have hM1 := hMmm_M w hw
    have hsp := hinter_split w
    omega
  have hMrem_M : ∀ w ∈ M_rem, (H.neighborFinset w ∩ M).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w' hw'
    obtain ⟨hwM, hnot⟩ := mem_sdiff.mp hw
    obtain ⟨hww', hw'M⟩ := mem_inter.mp hw'
    exact hnot (mem_filter.mpr ⟨hwM, w', hw'M, (H.mem_neighborFinset w w').mp hww'⟩)
  let c_mm : ℕ := M_mm.card
  let e_ms : ℕ := ∑ w ∈ M, (H.neighborFinset w ∩ S1).card
  let E_M : ℕ := ∑ w ∈ M, (H.neighborFinset w ∩ L3).card
  let E_S : ℕ := ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card
  have hsum_M_M : ∑ w ∈ M, (H.neighborFinset w ∩ M).card = c_mm := by
    have hdisj : Disjoint M_mm M_rem := Finset.disjoint_sdiff
    have hunion : M_mm ∪ M_rem = M := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp]
    rw [Finset.sum_congr rfl (fun w hw => hMmm_M w hw), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun w hw => hMrem_M w hw), Finset.sum_const_zero, add_zero]
  have he_ms_bound : 2 * c_mm + e_ms ≤ 2 * M.card := by
    have hdisj : Disjoint M_mm M_rem := Finset.disjoint_sdiff
    have hunion : M_mm ∪ M_rem = M := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have heq : e_ms = ∑ w ∈ M_rem, (H.neighborFinset w ∩ S1).card := by
      have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ S1).card) hdisj
      rw [hunion] at hsp
      change ∑ w ∈ M, (H.neighborFinset w ∩ S1).card = _
      rw [hsp, Finset.sum_congr rfl (fun w hw => hMmm_S w hw), Finset.sum_const_zero, zero_add]
    have hle : e_ms ≤ 2 * M_rem.card := by
      rw [heq]
      calc ∑ w ∈ M_rem, (H.neighborFinset w ∩ S1).card
          ≤ ∑ _w ∈ M_rem, 2 := Finset.sum_le_sum fun w hw => by
            have hwM : w ∈ M := (mem_sdiff.mp hw).1
            have := hM_deg w hwM
            have := hinter_split w
            omega
        _ = 2 * M_rem.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [c_mm]
    omega
  have hEM_eq : E_M + c_mm + e_ms = 2 * M.card := by
    have hsum : ∑ w ∈ M,
        ((H.neighborFinset w ∩ M).card + (H.neighborFinset w ∩ S1).card +
          (H.neighborFinset w ∩ L3).card) = 2 * M.card := by
      have hterm : ∀ w ∈ M,
          (H.neighborFinset w ∩ M).card + (H.neighborFinset w ∩ S1).card +
            (H.neighborFinset w ∩ L3).card = 2 := by
        intro w hw
        have := hM_deg w hw
        have := hinter_split w
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_M_M] at hsum
    change c_mm + e_ms + E_M = 2 * M.card at hsum
    omega
  let S1_m : Finset W := S1.filter (fun u => ∃ w ∈ M, H.Adj u w)
  let S1_o : Finset W := S1 \ S1_m
  have hS1_part : S1_m.card + S1_o.card = S1.card := by
    simpa [S1_o, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => ∃ w ∈ M, H.Adj u w) S1)
  have hS1m_M : ∀ u ∈ S1_m, (H.neighborFinset u ∩ M).card = 1 := by
    intro u hu
    obtain ⟨huS, w, hwM, huw⟩ := mem_filter.mp hu
    have hle1 := hmrule u (mem_union_left _ (mem_union_right _ huS)) w hwM huw
    have hge1 : 1 ≤ (H.neighborFinset u ∩ M).card :=
      Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset u w).mpr huw, hwM⟩⟩
    have hsp := hinter_split u
    omega
  have hS1m_L3 : ∀ u ∈ S1_m, (H.neighborFinset u ∩ L3).card = 2 := by
    intro u hu
    obtain ⟨huS, w, hwM, huw⟩ := mem_filter.mp hu
    have hle1 := hmrule u (mem_union_left _ (mem_union_right _ huS)) w hwM huw
    have hM1 := hS1m_M u hu
    have hsp := hinter_split u
    have hd := hS_deg u huS
    omega
  have hS1o_M : ∀ u ∈ S1_o, (H.neighborFinset u ∩ M).card = 0 := by
    intro u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨huS, hnot⟩ := mem_sdiff.mp hu
    obtain ⟨huw, hwM⟩ := mem_inter.mp hw
    exact hnot (mem_filter.mpr ⟨huS, w, hwM, (H.mem_neighborFinset u w).mp huw⟩)
  have he_ms_eq_S1m : e_ms = S1_m.card := by
    dsimp only [e_ms]
    rw [double_count_adj H M S1]
    have hdisj : Disjoint S1_m S1_o := Finset.disjoint_sdiff
    have hunion : S1_m ∪ S1_o = S1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun u => (H.neighborFinset u ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun u hu => hS1m_M u hu), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun u hu => hS1o_M u hu), Finset.sum_const_zero, add_zero]
  have hES_ge : S1.card + e_ms ≤ E_S := by
    have hdisj : Disjoint S1_m S1_o := Finset.disjoint_sdiff
    have hunion : S1_m ∪ S1_o = S1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1 : E_S = ∑ u ∈ S1_m, (H.neighborFinset u ∩ L3).card +
        ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := by
      have hsp := Finset.sum_union (f := fun u => (H.neighborFinset u ∩ L3).card) hdisj
      rw [hunion] at hsp
      exact hsp
    have h2 : ∑ u ∈ S1_m, (H.neighborFinset u ∩ L3).card = 2 * S1_m.card := by
      rw [Finset.sum_congr rfl (fun u hu => hS1m_L3 u hu), Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : S1_o.card ≤ ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := by
      calc S1_o.card = ∑ _u ∈ S1_o, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ S1_o, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
          have huS : u ∈ S1 := (mem_sdiff.mp hu).1
          have hd := hS_deg u huS
          have h2u := hdeg2 u (mem_union_left _ (mem_union_right _ huS))
          omega
    omega
  let L3_M : Finset W := L3.filter (fun t => ∃ w ∈ M, H.Adj t w)
  let L3_S : Finset W := L3 \ L3_M
  have hL3_part : L3_M.card + L3_S.card = L3.card := by
    simpa [L3_S, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M, H.Adj t w) L3)
  have hL3M_M : ∀ t ∈ L3_M, (H.neighborFinset t ∩ M).card = 1 := by
    intro t ht
    obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
    have hle1 := hmrule t (mem_union_right _ htL3) w hwM htw
    have hge1 : 1 ≤ (H.neighborFinset t ∩ M).card :=
      Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
    have hsp := hinter_split t
    omega
  have hL3M_S : ∀ t ∈ L3_M, (H.neighborFinset t ∩ S1).card = 0 := by
    intro t ht
    obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
    have hle1 := hmrule t (mem_union_right _ htL3) w hwM htw
    have hM1 := hL3M_M t ht
    have hsp := hinter_split t
    omega
  have hL3S_M : ∀ t ∈ L3_S, (H.neighborFinset t ∩ M).card = 0 := by
    intro t ht
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨htL3, hnot⟩ := mem_sdiff.mp ht
    obtain ⟨htw, hwM⟩ := mem_inter.mp hw
    exact hnot (mem_filter.mpr ⟨htL3, w, hwM, (H.mem_neighborFinset t w).mp htw⟩)
  have hEM_eq_L3M : E_M = L3_M.card := by
    dsimp only [E_M]
    rw [double_count_adj H M L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun t ht => hL3M_M t ht), Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun t ht => hL3S_M t ht), Finset.sum_const_zero, add_zero]
  have hES_le_L3S : E_S ≤ 2 * L3_S.card := by
    dsimp only [E_S]
    rw [double_count_adj H S1 L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1).card) hdisj
    rw [hunion] at hsp
    rw [hsp, Finset.sum_congr rfl (fun t ht => hL3M_S t ht), Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_S, (H.neighborFinset t ∩ S1).card
        ≤ ∑ _t ∈ L3_S, 2 := Finset.sum_le_sum fun t ht => by
          have htL3 : t ∈ L3 := (mem_sdiff.mp ht).1
          have h2t := hdeg2 t (mem_union_right _ htL3)
          have hsp := hinter_split t
          omega
      _ = 2 * L3_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega
private lemma c8_cross_sector_step
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 q1 q2 w1 w2 u : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hq1 : q1 ∈ L1) (hq2 : q2 ∈ L1) (hq12 : q1 ≠ q2)
    (e1q1 : H.Adj r1 q1) (e2q2 : H.Adj r2 q2)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2) (hw12 : w1 ≠ w2)
    (hu_not : u ∉ L0 ∪ L1) (huw1 : H.Adj u w1) (huw2 : H.Adj u w2)
    (hw1q : H.Adj w1 q1) (hw2q : H.Adj w2 q2) : False := by
  have h_r_q : ∀ r ∈ L0, ∀ q ∈ L1, r ≠ q := fun r hr q hq h => (Finset.disjoint_left.mp h01) hr (h ▸ hq)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have h_s_u : ∀ s ∈ L0 ∪ L1, s ≠ u := fun s hs h => hu_not (h ▸ hs)
  have hnd : [r1, q1, w1, u, w2, q2, r2, r3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_q r1 hr1 q1 hq1, h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_s_u r1 (mem_union_left _ hr1), h_s_w r1 (mem_union_left _ hr1) w2 hw2,
        h_r_q r1 hr1 q2 hq2, hr12, hr31.symm⟩,
      ⟨h_s_w q1 (mem_union_right _ hq1) w1 hw1, h_s_u q1 (mem_union_right _ hq1),
        h_s_w q1 (mem_union_right _ hq1) w2 hw2, hq12,
        (h_r_q r2 hr2 q1 hq1).symm, (h_r_q r3 hr3 q1 hq1).symm⟩,
      ⟨(H.ne_of_adj huw1).symm, hw12, (h_s_w q2 (mem_union_right _ hq2) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm,
        (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm⟩,
      ⟨H.ne_of_adj huw2, (h_s_u q2 (mem_union_right _ hq2)).symm,
        (h_s_u r2 (mem_union_left _ hr2)).symm, (h_s_u r3 (mem_union_left _ hr3)).symm⟩,
      ⟨(h_s_w q2 (mem_union_right _ hq2) w2 hw2).symm,
        (h_s_w r2 (mem_union_left _ hr2) w2 hw2).symm,
        (h_s_w r3 (mem_union_left _ hr3) w2 hw2).symm⟩,
      ⟨(h_r_q r2 hr2 q2 hq2).symm, (h_r_q r3 hr3 q2 hq2).symm⟩,
      hr23⟩
  exact hno8 (cycle8_of_adj hnd e1q1 hw1q.symm huw1.symm huw2 hw2q e2q2.symm e23 e31)
private lemma c8_three_port_kill
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 : W} {S1' S2' S3' : Finset W} {p1 p2 p3 q1 q2 w0 w1 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3') (d23 : Disjoint S2' S3')
    (hp1 : p1 ∈ S1') (hp2 : p2 ∈ S2') (hp3 : p3 ∈ S3') (hq1 : q1 ∈ S1') (hq2 : q2 ∈ S2')
    (ar1p1 : H.Adj r1 p1) (ar2p2 : H.Adj r2 p2) (ar3p3 : H.Adj r3 p3)
    (ar1q1 : H.Adj r1 q1) (ar2q2 : H.Adj r2 q2)
    (hw0 : w0 ∈ L2) (hw1 : w1 ∈ L2) (hne : w1 ≠ w0)
    (w0p1 : H.Adj w0 p1) (w0p2 : H.Adj w0 p2) (w0p3 : H.Adj w0 p3)
    (w1q1 : H.Adj w1 q1) (w1q2 : H.Adj w1 q2) : False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  by_cases h1 : q1 = p1
  · by_cases h2 : q2 = p2
    · subst q1; subst q2
      rcases hc4 p1 w0 p2 w1 w0p1.symm w0p2 w1q2.symm w1q1 with h | h
      · exact (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)
      · exact hne h.symm
    · subst q1
      have hnd : [r2, q2, w1, p1, w0, p3, r3, r1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w1 hw1,
            h_r_l1 r2 hr2 p1 (hS1sub hp1), h_s_w r2 (mem_union_left _ hr2) w0 hw0,
            h_r_l1 r2 hr2 p3 (hS3sub hp3), hr23, hr12.symm⟩,
          ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
            h_s_w q2 (mem_union_right _ (hS2sub hq2)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d23) hq2 (h ▸ hp3)),
            (h_r_l1 r3 hr3 q2 (hS2sub hq2)).symm, (h_r_l1 r1 hr1 q2 (hS2sub hq2)).symm⟩,
          ⟨(h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1).symm, hne,
            (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
            (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
            (h_s_w r1 (mem_union_left _ hr1) w1 hw1).symm⟩,
          ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d13) hp1 (h ▸ hp3)),
            (h_r_l1 r3 hr3 p1 (hS1sub hp1)).symm, (h_r_l1 r1 hr1 p1 (hS1sub hp1)).symm⟩,
          ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w0 hw0).symm,
            (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm,
            (h_s_w r1 (mem_union_left _ hr1) w0 hw0).symm⟩,
          ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r1 hr1 p3 (hS3sub hp3)).symm⟩,
          hr31⟩
      exact hno8 (cycle8_of_adj hnd ar2q2 w1q2.symm w1q1 w0p1.symm w0p3 ar3p3.symm e31 e12)
  · by_cases h2 : q2 = p2
    · subst q2
      have hnd : [r1, q1, w1, p2, w0, p3, r3, r2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r1 hr1 q1 (hS1sub hq1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
            h_r_l1 r1 hr1 p2 (hS2sub hp2), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
            h_r_l1 r1 hr1 p3 (hS3sub hp3), hr31.symm, hr12⟩,
          ⟨h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2)),
            h_s_w q1 (mem_union_right _ (hS1sub hq1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d13) hq1 (h ▸ hp3)),
            (h_r_l1 r3 hr3 q1 (hS1sub hq1)).symm, (h_r_l1 r2 hr2 q1 (hS1sub hq1)).symm⟩,
          ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm, hne,
            (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
            (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
            (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm⟩,
          ⟨h_s_w p2 (mem_union_right _ (hS2sub hp2)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d23) hp2 (h ▸ hp3)),
            (h_r_l1 r3 hr3 p2 (hS2sub hp2)).symm, (h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm⟩,
          ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w0 hw0).symm,
            (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm,
            (h_s_w r2 (mem_union_left _ hr2) w0 hw0).symm⟩,
          ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r2 hr2 p3 (hS3sub hp3)).symm⟩,
          hr23.symm⟩
      exact hno8 (cycle8_of_adj hnd ar1q1 w1q1.symm w1q2 w0p2.symm w0p3 ar3p3.symm e23.symm e12.symm)
    · have hnd : [r1, p1, w0, p2, r2, q2, w1, q1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
            h_r_l1 r1 hr1 p2 (hS2sub hp2), hr12, h_r_l1 r1 hr1 q2 (hS2sub hq2),
            h_s_w r1 (mem_union_left _ hr1) w1 hw1, h_r_l1 r1 hr1 q1 (hS1sub hq1)⟩,
          ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w0 hw0,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
            (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm,
            (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
            h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1, Ne.symm h1⟩,
          ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w0 hw0).symm,
            (h_s_w r2 (mem_union_left _ hr2) w0 hw0).symm,
            (h_s_w q2 (mem_union_right _ (hS2sub hq2)) w0 hw0).symm, Ne.symm hne,
            (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w0 hw0).symm⟩,
          ⟨(h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm, Ne.symm h2,
            h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2))⟩,
          ⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w1 hw1,
            h_r_l1 r2 hr2 q1 (hS1sub hq1)⟩,
          ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1,
            (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hq2))⟩,
          (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1).symm⟩
      exact hno8 (cycle8_of_adj hnd ar1p1 w0p1.symm w0p2 ar2p2.symm ar2q2 w1q2.symm w1q1 ar1q1.symm)
private lemma c8_no_pivot
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 : W} {S1' S2' S3' : Finset W} {p1 p2 p3 w1 w2 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3') (d23 : Disjoint S2' S3')
    (hp1 : p1 ∈ S1') (hp2 : p2 ∈ S2') (hp3 : p3 ∈ S3')
    (ar1p1 : H.Adj r1 p1) (ar3p3 : H.Adj r3 p3)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2) (hw12 : w1 ≠ w2)
    (w1p1 : H.Adj w1 p1) (w1p2 : H.Adj w1 p2) (w2p2 : H.Adj w2 p2) (w2p3 : H.Adj w2 p3) :
    False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hnd : [r1, p1, w1, p2, w2, p3, r3, r2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_r_l1 r1 hr1 p2 (hS2sub hp2), h_s_w r1 (mem_union_left _ hr1) w2 hw2,
        h_r_l1 r1 hr1 p3 (hS3sub hp3), hr31.symm, hr12⟩,
      ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
        h_s_w p1 (mem_union_right _ (hS1sub hp1)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d13) hp1 (h ▸ hp3)),
        (h_r_l1 r3 hr3 p1 (hS1sub hp1)).symm, (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm⟩,
      ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm, hw12,
        (h_s_w p3 (mem_union_right _ (hS3sub hp3)) w1 hw1).symm,
        (h_s_w r3 (mem_union_left _ hr3) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm⟩,
      ⟨h_s_w p2 (mem_union_right _ (hS2sub hp2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d23) hp2 (h ▸ hp3)),
        (h_r_l1 r3 hr3 p2 (hS2sub hp2)).symm, (h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm⟩,
      ⟨(h_s_w p3 (mem_union_right _ (hS3sub hp3)) w2 hw2).symm,
        (h_s_w r3 (mem_union_left _ hr3) w2 hw2).symm,
        (h_s_w r2 (mem_union_left _ hr2) w2 hw2).symm⟩,
      ⟨(h_r_l1 r3 hr3 p3 (hS3sub hp3)).symm, (h_r_l1 r2 hr2 p3 (hS3sub hp3)).symm⟩,
      hr23.symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p1 w1p1.symm w1p2 w2p2.symm w2p3 ar3p3.symm e23.symm e12.symm)
private lemma c8_no_match2
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 : W} {S1' S2' : Finset W} {p1 q1 p2 q2 w1 w2 : W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr12 : r1 ≠ r2)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (d12 : Disjoint S1' S2')
    (hp1 : p1 ∈ S1') (hq1 : q1 ∈ S1') (hpq1 : p1 ≠ q1)
    (hp2 : p2 ∈ S2') (hq2 : q2 ∈ S2') (hpq2 : p2 ≠ q2)
    (ar1p1 : H.Adj r1 p1) (ar1q1 : H.Adj r1 q1) (ar2p2 : H.Adj r2 p2) (ar2q2 : H.Adj r2 q2)
    (hw1 : w1 ∈ L2) (hw2 : w2 ∈ L2)
    (w1p1 : H.Adj w1 p1) (w1p2 : H.Adj w1 p2) (w2q1 : H.Adj w2 q1) (w2q2 : H.Adj w2 q2) :
    False := by
  have h_r_l1 : ∀ r ∈ L0, ∀ x ∈ L1, r ≠ x := fun r hr x hx h => (Finset.disjoint_left.mp h01) hr (h ▸ hx)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hw12 : w1 ≠ w2 := by
    rintro rfl
    rcases hc4 p1 w1 q1 r1 w1p1.symm w2q1 ar1q1.symm ar1p1 with h | h
    · exact hpq1 h
    · exact h_s_w r1 (mem_union_left _ hr1) w1 hw1 h.symm
  have hnd : [r1, p1, w1, p2, r2, q2, w2, q1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p1 (hS1sub hp1), h_s_w r1 (mem_union_left _ hr1) w1 hw1,
        h_r_l1 r1 hr1 p2 (hS2sub hp2), hr12, h_r_l1 r1 hr1 q2 (hS2sub hq2),
        h_s_w r1 (mem_union_left _ hr1) w2 hw2, h_r_l1 r1 hr1 q1 (hS1sub hq1)⟩,
      ⟨h_s_w p1 (mem_union_right _ (hS1sub hp1)) w1 hw1,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hp2)),
        (h_r_l1 r2 hr2 p1 (hS1sub hp1)).symm,
        (fun h => (Finset.disjoint_left.mp d12) hp1 (h ▸ hq2)),
        h_s_w p1 (mem_union_right _ (hS1sub hp1)) w2 hw2, hpq1⟩,
      ⟨(h_s_w p2 (mem_union_right _ (hS2sub hp2)) w1 hw1).symm,
        (h_s_w r2 (mem_union_left _ hr2) w1 hw1).symm,
        (h_s_w q2 (mem_union_right _ (hS2sub hq2)) w1 hw1).symm, hw12,
        (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w1 hw1).symm⟩,
      ⟨(h_r_l1 r2 hr2 p2 (hS2sub hp2)).symm, hpq2,
        h_s_w p2 (mem_union_right _ (hS2sub hp2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hp2))⟩,
      ⟨h_r_l1 r2 hr2 q2 (hS2sub hq2), h_s_w r2 (mem_union_left _ hr2) w2 hw2,
        h_r_l1 r2 hr2 q1 (hS1sub hq1)⟩,
      ⟨h_s_w q2 (mem_union_right _ (hS2sub hq2)) w2 hw2,
        (fun h => (Finset.disjoint_left.mp d12) hq1 (h ▸ hq2))⟩,
      (h_s_w q1 (mem_union_right _ (hS1sub hq1)) w2 hw2).symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p1 w1p1.symm w1p2 ar2p2.symm ar2q2 w2q2.symm w2q1 ar1q1.symm)
private lemma c8_two_port_parent_iso
    {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r3 : W} {S1' S2' S3' : Finset W} {p q r w0 u v : W}
    (hr1 : r1 ∈ L0) (hr3 : r3 ∈ L0) (hr13 : r1 ≠ r3) (er13 : H.Adj r1 r3)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (hS3sub : S3' ⊆ L1)
    (d12 : Disjoint S1' S2') (d13 : Disjoint S1' S3')
    (hp : p ∈ S1') (hq : q ∈ S2') (hr : r ∈ S3') (hrq : r ≠ q)
    (ar1p : H.Adj r1 p) (ar3r : H.Adj r3 r)
    (hw0 : w0 ∈ L2) (hu : u ∈ L2) (hv : v ∈ L2)
    (huw0 : u ≠ w0) (hvw0 : v ≠ w0) (huv : u ≠ v)
    (w0p : H.Adj w0 p) (w0q : H.Adj w0 q) (vq : H.Adj v q) (ur : H.Adj u r) :
    ¬ H.Adj u v := by
  intro huv_adj
  have h_r_l1 : ∀ x ∈ L0, ∀ y ∈ L1, x ≠ y := fun x hx y hy h => (Finset.disjoint_left.mp h01) hx (h ▸ hy)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have hnd : [r1, p, w0, q, v, u, r, r3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h_r_l1 r1 hr1 p (hS1sub hp), h_s_w r1 (mem_union_left _ hr1) w0 hw0,
        h_r_l1 r1 hr1 q (hS2sub hq), h_s_w r1 (mem_union_left _ hr1) v hv,
        h_s_w r1 (mem_union_left _ hr1) u hu, h_r_l1 r1 hr1 r (hS3sub hr), hr13⟩,
      ⟨h_s_w p (mem_union_right _ (hS1sub hp)) w0 hw0,
        (fun h => (Finset.disjoint_left.mp d12) hp (h ▸ hq)),
        h_s_w p (mem_union_right _ (hS1sub hp)) v hv,
        h_s_w p (mem_union_right _ (hS1sub hp)) u hu,
        (fun h => (Finset.disjoint_left.mp d13) hp (h ▸ hr)),
        (h_r_l1 r3 hr3 p (hS1sub hp)).symm⟩,
      ⟨(h_s_w q (mem_union_right _ (hS2sub hq)) w0 hw0).symm, hvw0.symm, huw0.symm,
        (h_s_w r (mem_union_right _ (hS3sub hr)) w0 hw0).symm,
        (h_s_w r3 (mem_union_left _ hr3) w0 hw0).symm⟩,
      ⟨h_s_w q (mem_union_right _ (hS2sub hq)) v hv,
        h_s_w q (mem_union_right _ (hS2sub hq)) u hu, hrq.symm,
        (h_r_l1 r3 hr3 q (hS2sub hq)).symm⟩,
      ⟨huv.symm, (h_s_w r (mem_union_right _ (hS3sub hr)) v hv).symm,
        (h_s_w r3 (mem_union_left _ hr3) v hv).symm⟩,
      ⟨(h_s_w r (mem_union_right _ (hS3sub hr)) u hu).symm,
        (h_s_w r3 (mem_union_left _ hr3) u hu).symm⟩,
      (h_r_l1 r3 hr3 r (hS3sub hr)).symm⟩
  exact hno8 (cycle8_of_adj hnd ar1p w0p.symm w0q vq.symm huv_adj.symm ur ar3r.symm er13.symm)
private lemma bip_twoport_bound
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 M2 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (hM2sub : M2 ⊆ L2)
    (r1 r2 : W) (S1' S2' : Finset W)
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr12 : r1 ≠ r2)
    (hS1sub : S1' ⊆ L1) (hS2sub : S2' ⊆ L1) (d12 : Disjoint S1' S2')
    (hS1c : S1'.card = 2) (hS2c : S2'.card = 2)
    (hS1a : ∀ x ∈ S1', H.Adj r1 x) (hS2a : ∀ y ∈ S2', H.Adj r2 y) :
    let MXY := M2.filter (fun w => (∃ x ∈ S1', H.Adj w x) ∧ (∃ y ∈ S2', H.Adj w y))
    let VXY := (S1' ∪ S2').filter (fun u => ∃ w ∈ MXY, H.Adj w u)
    MXY.card ≤ 2 ∧ (MXY.Nonempty → MXY.card + 1 ≤ VXY.card) := by
  classical
  intro MXY VXY
  have huniq_pair : ∀ w1 ∈ MXY, ∀ w2 ∈ MXY, ∀ x ∈ S1', ∀ y ∈ S2',
      H.Adj w1 x → H.Adj w1 y → H.Adj w2 x → H.Adj w2 y → w1 = w2 := by
    intro w1 _ w2 _ x hx y hy e1x e1y e2x e2y
    rcases hc4 x w1 y w2 e1x.symm e1y e2y.symm e2x with h | h
    · exact ((Finset.disjoint_left.mp d12) hx (h ▸ hy)).elim
    · exact h
  have hle2 : MXY.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨hw1M2, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨x2, hx2, e2x⟩, ⟨y2, hy2, e2y⟩⟩ := mem_filter.mp hw2
    obtain ⟨hw3M2, ⟨x3, hx3, e3x⟩, ⟨y3, hy3, e3y⟩⟩ := mem_filter.mp hw3
    have hshare : ∀ wa wb xa xb ya yb, wa ∈ MXY → wb ∈ MXY → wa ∈ L2 → wb ∈ L2 → wa ≠ wb →
        xa ∈ S1' → xb ∈ S1' → ya ∈ S2' → yb ∈ S2' →
        H.Adj wa xa → H.Adj wa ya → H.Adj wb xb → H.Adj wb yb →
        (xa = xb ∧ ya ≠ yb) ∨ (xa ≠ xb ∧ ya = yb) := by
      intro wa wb xa xb ya yb hwa hwb hwaL hwbL hwne hxa hxb hya hyb eax eay ebx eby
      by_cases hx : xa = xb
      · by_cases hy : ya = yb
        · subst hx; subst hy
          exact (hwne (huniq_pair wa hwa wb hwb xa hxa ya hya eax eay ebx eby)).elim
        · exact Or.inl ⟨hx, hy⟩
      · by_cases hy : ya = yb
        · exact Or.inr ⟨hx, hy⟩
        · exact (c8_no_match2 hc4 hno8 h01 h012 hr1 hr2 hr12 hS1sub hS2sub d12
            hxa hxb hx hya hyb hy (hS1a xa hxa) (hS1a xb hxb) (hS2a ya hya) (hS2a yb hyb)
            hwaL hwbL eax eay ebx eby).elim
    have h12s := hshare w1 w2 x1 x2 y1 y2 hw1 hw2 (hM2sub hw1M2) (hM2sub hw2M2) h12 hx1 hx2 hy1 hy2 e1x e1y e2x e2y
    have h13s := hshare w1 w3 x1 x3 y1 y3 hw1 hw3 (hM2sub hw1M2) (hM2sub hw3M2) h13 hx1 hx3 hy1 hy3 e1x e1y e3x e3y
    have h23s := hshare w2 w3 x2 x3 y2 y3 hw2 hw3 (hM2sub hw2M2) (hM2sub hw3M2) h23 hx2 hx3 hy2 hy3 e2x e2y e3x e3y
    have hno3 : ∀ (T : Finset W), T.card = 2 → ∀ u1 u2 u3, u1 ∈ T → u2 ∈ T → u3 ∈ T →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → False := by
      intro T hTc u1 u2 u3 h1 h2 h3 n12 n13 n23
      have hc3 : ({u1, u2, u3} : Finset W).card = 3 := by
        rw [card_insert_of_notMem (by simp [n12, n13]), card_pair n23]
      have hle := Finset.card_le_card (show ({u1, u2, u3} : Finset W) ⊆ T by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    rcases h12s with ⟨hx12, hy12⟩ | ⟨hx12, hy12⟩ <;>
      rcases h13s with ⟨hx13, hy13⟩ | ⟨hx13, hy13⟩ <;>
      rcases h23s with ⟨hx23, hy23⟩ | ⟨hx23, hy23⟩
    · exact hno3 S2' hS2c y1 y2 y3 hy1 hy2 hy3 hy12 hy13 hy23
    · exact hx23 (hx12.symm.trans hx13)
    · exact hx13 (hx12.trans hx23)
    · exact hy12 (hy13.trans hy23.symm)
    · exact hx12 (hx13.trans hx23.symm)
    · exact hy13 (hy12.trans hy23)
    · exact hy23 (hy12.symm.trans hy13)
    · exact hno3 S1' hS1c x1 x2 x3 hx1 hx2 hx3 hx12 hx13 hx23
  refine ⟨hle2, fun hne => ?_⟩
  by_cases hc1 : MXY.card = 1
  · obtain ⟨w1, hw1⟩ := hne
    obtain ⟨_, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    have hsub : ({x1, y1} : Finset W) ⊆ VXY := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
      · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
    have hne_xy : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
    have := Finset.card_le_card hsub; rw [card_pair hne_xy] at this; omega
  · have hc2 : MXY.card = 2 := by have := Finset.card_pos.mpr hne; omega
    obtain ⟨w1, w2, h12, hMXY_eq⟩ := Finset.card_eq_two.mp hc2
    have hw1 : w1 ∈ MXY := by rw [hMXY_eq]; simp
    have hw2 : w2 ∈ MXY := by rw [hMXY_eq]; simp
    obtain ⟨hw1M2, ⟨x1, hx1, e1x⟩, ⟨y1, hy1, e1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨x2, hx2, e2x⟩, ⟨y2, hy2, e2y⟩⟩ := mem_filter.mp hw2
    by_cases hx : x1 = x2
    · have hy : y1 ≠ y2 := by
        intro heq; subst hx; subst heq
        exact h12 (huniq_pair w1 hw1 w2 hw2 x1 hx1 y1 hy1 e1x e1y e2x e2y)
      have hsub : ({x1, y1, y2} : Finset W) ⊆ VXY := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy2, w2, hw2, e2y⟩
      have hxy1 : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
      have hxy2 : x1 ≠ y2 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy2)
      have := Finset.card_le_card hsub
      rw [card_insert_of_notMem (by simp [hxy1, hxy2]), card_pair hy] at this; omega
    · have hy : y1 = y2 := by
        by_contra hne_y
        exact c8_no_match2 hc4 hno8 h01 h012 hr1 hr2 hr12 hS1sub hS2sub d12
          hx1 hx2 hx hy1 hy2 hne_y (hS1a x1 hx1) (hS1a x2 hx2) (hS2a y1 hy1) (hS2a y2 hy2)
          (hM2sub hw1M2) (hM2sub hw2M2) e1x e1y e2x e2y
      have hsub : ({x1, x2, y1} : Finset W) ⊆ VXY := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1, e1x⟩
        · exact mem_filter.mpr ⟨mem_union_left _ hx2, w2, hw2, e2x⟩
        · exact mem_filter.mpr ⟨mem_union_right _ hy1, w1, hw1, e1y⟩
      have hxy1 : x1 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy1)
      have hxy2 : x2 ≠ y1 := fun h => (Finset.disjoint_left.mp d12) hx2 (h ▸ hy1)
      have := Finset.card_le_card hsub
      rw [card_insert_of_notMem (by simp [hx, hxy1]), card_pair hxy2] at this; omega
private lemma deg_L2_le2_and_mrule
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c : W} {L0 A B C L1 L2 L3 M : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hM_sub : M ⊆ L2)
    (hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z))) :
    (∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C))) ∧
    (∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2) ∧
    (∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) := by
  classical
  have hu_not_S01 : ∀ u ∈ L2 ∪ L3, u ∉ L0 ∪ L1 := by
    intro u hu huS
    rcases mem_union.mp hu with hu2 | hu3
    · exact (Finset.disjoint_left.mp h012) huS hu2
    · exact (Finset.disjoint_left.mp h0123) (mem_union_left _ huS) hu3
  have hcross : ∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C)) := by
    intro u hu w1 w2 p1 p2 hw1 hw2 hw12 huw1 huw2 hp1 hp2 hw1p1 hw2p2 hdiff
    rcases hdiff with ⟨hp1A, hp2B⟩ | ⟨hp1A, hp2C⟩ | ⟨hp1B, hp2C⟩
    · exact c8_cross_sector_step hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hbc hca
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hAB) hp1A (h ▸ hp2B))
        (hA_adj p1 hp1A) (hB_adj p2 hp2B) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
    · exact c8_cross_sector_step hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hbc.symm hab.symm
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hAC) hp1A (h ▸ hp2C))
        (hA_adj p1 hp1A) (hC_adj p2 hp2C) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
    · exact c8_cross_sector_step hno8 h01 h012 hb0 hc0 ha0 hbc_ne hca_ne hab_ne hca hab
        hp1 hp2 (fun h => (Finset.disjoint_left.mp hBC) hp1B (h ▸ hp2C))
        (hB_adj p1 hp1B) (hC_adj p2 hp2C) hw1 hw2 hw12 (hu_not_S01 u hu) huw1 huw2 hw1p1 hw2p2
  have hsec : ∀ p ∈ L1, p ∈ A ∨ p ∈ B ∨ p ∈ C := by
    intro p hp; rw [hL1_eq] at hp
    rcases mem_union.mp hp with hAB' | hC'
    · rcases mem_union.mp hAB' with hA' | hB'
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr hC')
  have hdeg2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2 := by
    intro u hu
    by_contra hgt
    push Not at hgt
    obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨huw1, hw1L2⟩ := mem_inter.mp hw1
    obtain ⟨huw2, hw2L2⟩ := mem_inter.mp hw2
    obtain ⟨huw3, hw3L2⟩ := mem_inter.mp hw3
    have e1 := (H.mem_neighborFinset u w1).mp huw1
    have e2 := (H.mem_neighborFinset u w2).mp huw2
    have e3 := (H.mem_neighborFinset u w3).mp huw3
    obtain ⟨p1, hp1, hw1p1⟩ := hL2_par w1 hw1L2
    obtain ⟨p2, hp2, hw2p2⟩ := hL2_par w2 hw2L2
    obtain ⟨p3, hp3, hw3p3⟩ := hL2_par w3 hw3L2
    have hsame_p : ∀ wi wj pi pj, wi ≠ wj → H.Adj u wi → H.Adj u wj →
        pi ∈ L1 → H.Adj wi pi → H.Adj wj pj → pi ≠ pj := by
      intro wi wj pi pj hwij hui huj hpi hwip hwjp heq
      subst heq
      rcases hc4 wi u wj pi hui.symm huj hwjp hwip.symm with h | h
      · exact hwij h
      · exact hu_not_S01 u hu (h ▸ mem_union_right _ hpi)
    have hp12 := hsame_p w1 w2 p1 p2 h12 e1 e2 hp1 hw1p1 hw2p2
    have hp13 := hsame_p w1 w3 p1 p3 h13 e1 e3 hp1 hw1p1 hw3p3
    have hp23 := hsame_p w2 w3 p2 p3 h23 e2 e3 hp2 hw2p2 hw3p3
    have hsame_s : ∀ wi wj pi pj, wi ∈ L2 → wj ∈ L2 → wi ≠ wj → H.Adj u wi → H.Adj u wj →
        pi ∈ L1 → pj ∈ L1 → H.Adj wi pi → H.Adj wj pj →
        (pi ∈ A ∧ pj ∈ A) ∨ (pi ∈ B ∧ pj ∈ B) ∨ (pi ∈ C ∧ pj ∈ C) := by
      intro wi wj pi pj hwi hwj hwij hui huj hpi hpj hwip hwjp
      have h1 := hcross u hu wi wj pi pj hwi hwj hwij hui huj hpi hpj hwip hwjp
      have h2 := hcross u hu wj wi pj pi hwj hwi hwij.symm huj hui hpj hpi hwjp hwip
      rcases hsec pi hpi with hA1 | hB1 | hC1 <;> rcases hsec pj hpj with hA2 | hB2 | hC2
      · exact Or.inl ⟨hA1, hA2⟩
      · exact (h1 (Or.inl ⟨hA1, hB2⟩)).elim
      · exact (h1 (Or.inr (Or.inl ⟨hA1, hC2⟩))).elim
      · exact (h2 (Or.inl ⟨hA2, hB1⟩)).elim
      · exact Or.inr (Or.inl ⟨hB1, hB2⟩)
      · exact (h1 (Or.inr (Or.inr ⟨hB1, hC2⟩))).elim
      · exact (h2 (Or.inr (Or.inl ⟨hA2, hC1⟩))).elim
      · exact (h2 (Or.inr (Or.inr ⟨hB2, hC1⟩))).elim
      · exact Or.inr (Or.inr ⟨hC1, hC2⟩)
    have h12s := hsame_s w1 w2 p1 p2 hw1L2 hw2L2 h12 e1 e2 hp1 hp2 hw1p1 hw2p2
    have h13s := hsame_s w1 w3 p1 p3 hw1L2 hw3L2 h13 e1 e3 hp1 hp3 hw1p1 hw3p3
    have hcard3 : ({p1, p2, p3} : Finset W).card = 3 := by
      rw [card_insert_of_notMem (by simp [hp12, hp13]), card_pair hp23]
    rcases h12s with ⟨h1A, h2A⟩ | ⟨h1B, h2B⟩ | ⟨h1C, h2C⟩
    · have h3A : p3 ∈ A := by
        rcases h13s with ⟨_, h3A⟩ | ⟨h1B, _⟩ | ⟨h1C, _⟩
        · exact h3A
        · exact ((Finset.disjoint_left.mp hAB) h1A h1B).elim
        · exact ((Finset.disjoint_left.mp hAC) h1A h1C).elim
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ A by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    · have h3B : p3 ∈ B := by
        rcases h13s with ⟨h1A, _⟩ | ⟨_, h3B⟩ | ⟨h1C, _⟩
        · exact ((Finset.disjoint_left.mp hAB) h1A h1B).elim
        · exact h3B
        · exact ((Finset.disjoint_left.mp hBC) h1B h1C).elim
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ B by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    · have h3C : p3 ∈ C := by
        rcases h13s with ⟨h1A, _⟩ | ⟨h1B, _⟩ | ⟨_, h3C⟩
        · exact ((Finset.disjoint_left.mp hAC) h1A h1C).elim
        · exact ((Finset.disjoint_left.mp hBC) h1B h1C).elim
        · exact h3C
      have hle := Finset.card_le_card (show ({p1, p2, p3} : Finset W) ⊆ C by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      omega
  have hmrule : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu w hwM huw
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    by_contra h12
    have hwL2 : w ∈ L2 := hM_sub hwM
    have hw1L2 : w1 ∈ L2 := (mem_inter.mp hw1).2
    have hw2L2 : w2 ∈ L2 := (mem_inter.mp hw2).2
    have huw1 : H.Adj u w1 := (H.mem_neighborFinset u w1).mp (mem_inter.mp hw1).1
    have huw2 : H.Adj u w2 := (H.mem_neighborFinset u w2).mp (mem_inter.mp hw2).1
    have ⟨w', hw'L2, huw', hww'⟩ : ∃ w' ∈ L2, H.Adj u w' ∧ w ≠ w' := by
      by_cases h : w = w1
      · exact ⟨w2, hw2L2, huw2, h ▸ h12⟩
      · exact ⟨w1, hw1L2, huw1, h⟩
    obtain ⟨p', hp', hw'p'⟩ := hL2_par w' hw'L2
    rcases hsec p' hp' with hp'A | hp'B | hp'C
    · rcases hM_two w hwM with ⟨_, ⟨y, hyB, hwy⟩⟩ | ⟨_, ⟨z, hzC, hwz⟩⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact hcross u hu w' w p' y hw'L2 hwL2 hww'.symm huw' huw hp' (hBsub hyB) hw'p' hwy (Or.inl ⟨hp'A, hyB⟩)
      · exact hcross u hu w' w p' z hw'L2 hwL2 hww'.symm huw' huw hp' (hCsub hzC) hw'p' hwz (Or.inr (Or.inl ⟨hp'A, hzC⟩))
      · exact hcross u hu w' w p' y hw'L2 hwL2 hww'.symm huw' huw hp' (hBsub hyB) hw'p' hwy (Or.inl ⟨hp'A, hyB⟩)
    · rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨_, ⟨z, hzC, hwz⟩⟩
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inl ⟨hxA, hp'B⟩)
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inl ⟨hxA, hp'B⟩)
      · exact hcross u hu w' w p' z hw'L2 hwL2 hww'.symm huw' huw hp' (hCsub hzC) hw'p' hwz (Or.inr (Or.inr ⟨hp'B, hzC⟩))
    · rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inr (Or.inl ⟨hxA, hp'C⟩))
      · exact hcross u hu w w' x p' hwL2 hw'L2 hww' huw huw' (hAsub hxA) hp' hwx hw'p' (Or.inr (Or.inl ⟨hxA, hp'C⟩))
      · exact hcross u hu w w' y p' hwL2 hw'L2 hww' huw huw' (hBsub hyB) hp' hwy hw'p' (Or.inr (Or.inr ⟨hyB, hp'C⟩))
  exact ⟨hcross, hdeg2, hmrule⟩
private lemma leaf_case_thirty_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c c1 c2 : W} {L0 A B C L1 L2 L3 M M2 M3 M_AB M_AC M_BC V_AB V_AC V_BC : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2) (_h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3)
    (hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hc12_ne : c1 ≠ c2) (hC_eq : C = {c1, c2}) (hc12 : H.Adj c1 c2)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3)
    (hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3)
    (hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 2)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hL1_deg_split : ∀ w : W,
      (H.neighborFinset w ∩ L1).card =
        (H.neighborFinset w ∩ A).card + (H.neighborFinset w ∩ B).card +
          (H.neighborFinset w ∩ C).card)
    (hle1_A : ∀ w ∈ L2, (H.neighborFinset w ∩ A).card ≤ 1)
    (hle1_B : ∀ w ∈ L2, (H.neighborFinset w ∩ B).card ≤ 1)
    (hle1_C : ∀ w ∈ L2, (H.neighborFinset w ∩ C).card ≤ 1)
    (hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3)
    (hM_eq : M = L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card))
    (hM2_eq : M2 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2))
    (hM3_eq : M3 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3))
    (hM_eq_M23 : M = M2 ∪ M3) (hM_card_eq : M.card = M2.card + M3.card)
    (hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card)
    (hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0)
    (hMAB_eq : M_AB = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)))
    (hMAC_eq : M_AC = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)))
    (hMBC_eq : M_BC = M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (hVAB_eq : V_AB = (A ∪ B).filter (fun u => ∃ w ∈ M_AB, H.Adj w u))
    (hVAC_eq : V_AC = (A ∪ C).filter (fun u => ∃ w ∈ M_AC, H.Adj w u))
    (hVBC_eq : V_BC = (B ∪ C).filter (fun u => ∃ w ∈ M_BC, H.Adj w u))
    (hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card)
    (hM2_disj_AC_BC : Disjoint M_AC M_BC)
    (hV_disj_AB_AC : Disjoint V_AB V_AC) (hV_disj_AB_BC : Disjoint V_AB V_BC)
    (hAB_b : M_AB.card ≤ 2 ∧ (M_AB.Nonempty → M_AB.card + 1 ≤ V_AB.card))
    (hAC_b : M_AC.card ≤ 2 ∧ (M_AC.Nonempty → M_AC.card + 1 ≤ V_AC.card))
    (hBC_b : M_BC.card ≤ 2 ∧ (M_BC.Nonempty → M_BC.card + 1 ≤ V_BC.card))
    (hcross : ∀ u ∈ L2 ∪ L3, ∀ w1 w2 p1 p2, w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 →
      H.Adj u w1 → H.Adj u w2 → p1 ∈ L1 → p2 ∈ L1 → H.Adj w1 p1 → H.Adj w2 p2 →
      ¬ ((p1 ∈ A ∧ p2 ∈ B) ∨ (p1 ∈ A ∧ p2 ∈ C) ∨ (p1 ∈ B ∧ p2 ∈ C)))
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) :
    33 ≤ Fintype.card W := by
  classical
  have hM_sub : M ⊆ L2 := hM_eq ▸ Finset.filter_subset _ _
  have hc1C : c1 ∈ C := by rw [hC_eq]; simp
  have hc2C : c2 ∈ C := by rw [hC_eq]; simp
  have h_r_l1 : ∀ x ∈ L0, ∀ y ∈ L1, x ≠ y := fun x hx y hy h => (Finset.disjoint_left.mp h01) hx (h ▸ hy)
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  have he1_eq : ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card = 16 := by
    rw [hL1_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hdeg_A_L2, Finset.sum_congr rfl hdeg_B_L2, Finset.sum_congr rfl hdeg_C_L2]
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hAc, hBc, hCc]
  let L2_Z : Finset W := L2.filter (fun w => ∃ z ∈ C, H.Adj w z)
  let L2_XY : Finset W := L2 \ L2_Z
  have hL2Z_card : L2_Z.card = 4 := by
    have hsum : ∑ z ∈ C, (H.neighborFinset z ∩ L2).card = 4 := by
      rw [Finset.sum_congr rfl hdeg_C_L2, Finset.sum_const, smul_eq_mul, hCc]
    have hsum2 : ∑ w ∈ L2_Z, (H.neighborFinset w ∩ C).card = 4 := by
      rw [← hsum, double_count_adj H C L2]
      have hdisj : Disjoint L2_Z L2_XY := Finset.disjoint_sdiff
      have hunion : L2_Z ∪ L2_XY = L2 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hsp := Finset.sum_union (f := fun w => (H.neighborFinset w ∩ C).card) hdisj
      rw [hunion] at hsp; rw [hsp]
      have hzero : ∀ w ∈ L2_XY, (H.neighborFinset w ∩ C).card = 0 := by
        intro w hw
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, z, (mem_inter.mp hz).2,
          (H.mem_neighborFinset w z).mp (mem_inter.mp hz).1⟩)
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, add_zero]
    have h1 : ∀ w ∈ L2_Z, (H.neighborFinset w ∩ C).card = 1 := by
      intro w hw
      obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp hw
      have hge := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
      have hle := hle1_C w hwL2; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hsum2
    exact hsum2
  have hkill_leaf_c8 : ∀ {r1 r2 : W} {S1' : Finset W} {p w1 w2 z z' : W},
      r1 ∈ L0 → r2 ∈ L0 → r1 ≠ r2 → r1 ≠ c → r2 ≠ c →
      H.Adj r1 r2 → H.Adj r2 c → H.Adj r1 p → p ∈ S1' → S1' ⊆ L1 → Disjoint S1' C →
      w1 ∈ L2 → w2 ∈ L2 → w1 ≠ w2 → H.Adj w1 p → H.Adj w1 w2 →
      z ∈ C → z' ∈ C → z ≠ z' → H.Adj w2 z → H.Adj z z' → False := by
    intro r1 r2 S1' p w1 w2 z z' hr1 hr2 hr12 hr1c hr2c er12 er2c er1p hpS hSsub dSC
      hw1L2 hw2L2 hw12 hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
    have hpL1 : p ∈ L1 := hSsub hpS
    have hnd : [r1, p, w1, w2, z, z', c, r2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨h_r_l1 r1 hr1 p hpL1, h_s_w r1 (mem_union_left _ hr1) w1 hw1L2,
          h_s_w r1 (mem_union_left _ hr1) w2 hw2L2, h_r_l1 r1 hr1 z (hCsub hzC),
          h_r_l1 r1 hr1 z' (hCsub hz'C), hr1c, hr12⟩,
        ⟨h_s_w p (mem_union_right _ hpL1) w1 hw1L2, h_s_w p (mem_union_right _ hpL1) w2 hw2L2,
          (fun h => (Finset.disjoint_left.mp dSC) hpS (h ▸ hzC)),
          (fun h => (Finset.disjoint_left.mp dSC) hpS (h ▸ hz'C)),
          (h_r_l1 c hc0 p hpL1).symm, (h_r_l1 r2 hr2 p hpL1).symm⟩,
        ⟨hw12, (h_s_w z (mem_union_right _ (hCsub hzC)) w1 hw1L2).symm,
          (h_s_w z' (mem_union_right _ (hCsub hz'C)) w1 hw1L2).symm,
          (h_s_w c (mem_union_left _ hc0) w1 hw1L2).symm,
          (h_s_w r2 (mem_union_left _ hr2) w1 hw1L2).symm⟩,
        ⟨(h_s_w z (mem_union_right _ (hCsub hzC)) w2 hw2L2).symm,
          (h_s_w z' (mem_union_right _ (hCsub hz'C)) w2 hw2L2).symm,
          (h_s_w c (mem_union_left _ hc0) w2 hw2L2).symm,
          (h_s_w r2 (mem_union_left _ hr2) w2 hw2L2).symm⟩,
        ⟨hzz'_ne, (h_r_l1 c hc0 z (hCsub hzC)).symm, (h_r_l1 r2 hr2 z (hCsub hzC)).symm⟩,
        ⟨(h_r_l1 c hc0 z' (hCsub hz'C)).symm, (h_r_l1 r2 hr2 z' (hCsub hz'C)).symm⟩,
        hr2c.symm⟩
    exact hno8 (cycle8_of_adj hnd er1p hw1p.symm h12 hw2z hzz' (hC_adj z' hz'C).symm er2c.symm er12.symm)
  have hno_edge_XY_Z : ∀ w1 ∈ L2_XY, ∀ w2 ∈ L2_Z, ¬ H.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 h12
    have hw1L2 : w1 ∈ L2 := (mem_sdiff.mp hw1).1
    obtain ⟨hw2L2, z, hzC, hw2z⟩ := mem_filter.mp hw2
    obtain ⟨z', hz'C, hzz'_ne, hzz'⟩ : ∃ z' ∈ C, z ≠ z' ∧ H.Adj z z' := by
      rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
      rcases hzC with rfl | rfl
      · exact ⟨c2, hc2C, hc12_ne, hc12⟩
      · exact ⟨c1, hc1C, hc12_ne.symm, hc12.symm⟩
    obtain ⟨p, hpL1, hw1p⟩ := hL2_par w1 hw1L2
    have hp_notC : p ∉ C := fun h => (mem_sdiff.mp hw1).2 (mem_filter.mpr ⟨hw1L2, p, h, hw1p⟩)
    rw [hL1_eq] at hpL1
    rcases mem_union.mp hpL1 with hpAB | hpC
    · rcases mem_union.mp hpAB with hpA | hpB
      · exact hkill_leaf_c8 ha0 hb0 hab_ne hca_ne.symm hbc_ne hab hbc (hA_adj p hpA) hpA hAsub hAC
          hw1L2 hw2L2 (H.ne_of_adj h12) hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
      · exact hkill_leaf_c8 hb0 ha0 hab_ne.symm hbc_ne hca_ne.symm hab.symm hca.symm (hB_adj p hpB) hpB hBsub hBC
          hw1L2 hw2L2 (H.ne_of_adj h12) hw1p h12 hzC hz'C hzz'_ne hw2z hzz'
    · exact hp_notC hpC
  have hno_edge_c1_c2 : ∀ w1 ∈ L2, ∀ w2 ∈ L2, H.Adj w1 c1 → H.Adj w2 c2 → ¬ H.Adj w1 w2 := by
    intro w1 hw1 w2 hw2 e1 e2 h12
    rcases hc4 c1 w1 w2 c2 e1.symm h12 e2 hc12.symm with h | h
    · exact h_s_w c1 (mem_union_right _ (hCsub hc1C)) w2 hw2 h
    · exact h_s_w c2 (mem_union_right _ (hCsub hc2C)) w1 hw1 h.symm
  have hmport_Z_deg0 : ∀ w ∈ L2_Z ∩ M, (H.neighborFinset w ∩ L2).card = 0 := by
    intro w hw
    obtain ⟨hwZ, hwM⟩ := mem_inter.mp hw
    obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp hwZ
    obtain ⟨z', hz'C, hzz'_ne, hzz'⟩ : ∃ z' ∈ C, z ≠ z' ∧ H.Adj z z' := by
      rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
      rcases hzC with rfl | rfl
      · exact ⟨c2, hc2C, hc12_ne, hc12⟩
      · exact ⟨c1, hc1C, hc12_ne.symm, hc12.symm⟩
    have hp_ex : ∃ p ∈ A ∪ B, H.Adj w p := by
      rcases hM_two w hwM with ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨x, hxA, hwx⟩, _⟩ | ⟨⟨y, hyB, hwy⟩, _⟩
      · exact ⟨x, mem_union_left _ hxA, hwx⟩
      · exact ⟨x, mem_union_left _ hxA, hwx⟩
      · exact ⟨y, mem_union_right _ hyB, hwy⟩
    obtain ⟨p, hpAB, hwp⟩ := hp_ex
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hwu_m, huL2⟩ := mem_inter.mp hu
    have hwu : H.Adj w u := (H.mem_neighborFinset w u).mp hwu_m
    by_cases huZ : u ∈ L2_Z
    · obtain ⟨_, zu, hzuC, huzu⟩ := mem_filter.mp huZ
      by_cases hzeq : zu = z
      · subst hzeq
        rcases mem_union.mp hpAB with hpA | hpB
        · exact hkill_leaf_c8 ha0 hb0 hab_ne hca_ne.symm hbc_ne hab hbc (hA_adj p hpA) hpA hAsub hAC
            hwL2 huL2 (H.ne_of_adj hwu) hwp hwu hzC hz'C hzz'_ne huzu hzz'
        · exact hkill_leaf_c8 hb0 ha0 hab_ne.symm hbc_ne hca_ne.symm hab.symm hca.symm (hB_adj p hpB) hpB hBsub hBC
            hwL2 huL2 (H.ne_of_adj hwu) hwp hwu hzC hz'C hzz'_ne huzu hzz'
      · rw [hC_eq] at hzC hzuC; simp only [mem_insert, mem_singleton] at hzC hzuC
        rcases hzC with rfl | rfl <;> rcases hzuC with rfl | rfl
        · exact hzeq rfl
        · exact hno_edge_c1_c2 w hwL2 u huL2 hwz huzu hwu
        · exact hno_edge_c1_c2 u huL2 w hwL2 huzu hwz hwu.symm
        · exact hzeq rfl
    · exact hno_edge_XY_Z u (mem_sdiff.mpr ⟨huL2, huZ⟩) w hwZ hwu.symm
  have hno_both_AC_BC : ¬ (M_AC.Nonempty ∧ M_BC.Nonempty) := by
    rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AC_BC) hw1 (h ▸ hw2)
    rw [hMAC_eq] at hw1; rw [hMBC_eq] at hw2
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, ⟨z1, hz1C, hw1z1⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨y, hyB, hw2y⟩, ⟨z2, hz2C, hw2z2⟩⟩ := mem_filter.mp hw2
    have hw1L2 : w1 ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw1M2)).1
    have hw2L2 : w2 ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw2M2)).1
    by_cases hz : z1 = z2
    · subst hz
      exact c8_no_pivot hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hca.symm hbc.symm
        hAsub hCsub hBsub hAC hAB hBC.symm hxA hz1C hyB (hA_adj x hxA) (hB_adj y hyB)
        hw1L2 hw2L2 hw12 hw1x hw1z1 hw2z2 hw2y
    · have hzz : H.Adj z1 z2 := by
        rw [hC_eq] at hz1C hz2C; simp only [mem_insert, mem_singleton] at hz1C hz2C
        rcases hz1C with rfl | rfl <;> rcases hz2C with rfl | rfl
        · exact (hz rfl).elim
        · exact hc12
        · exact hc12.symm
        · exact (hz rfl).elim
      have hnd : [a, x, w1, z1, z2, w2, y, b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h_r_l1 a ha0 x (hAsub hxA), h_s_w a (mem_union_left _ ha0) w1 hw1L2,
            h_r_l1 a ha0 z1 (hCsub hz1C), h_r_l1 a ha0 z2 (hCsub hz2C),
            h_s_w a (mem_union_left _ ha0) w2 hw2L2, h_r_l1 a ha0 y (hBsub hyB), hab_ne⟩,
          ⟨h_s_w x (mem_union_right _ (hAsub hxA)) w1 hw1L2,
            (fun h => (Finset.disjoint_left.mp hAC) hxA (h ▸ hz1C)),
            (fun h => (Finset.disjoint_left.mp hAC) hxA (h ▸ hz2C)),
            h_s_w x (mem_union_right _ (hAsub hxA)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hAB) hxA (h ▸ hyB)),
            (h_r_l1 b hb0 x (hAsub hxA)).symm⟩,
          ⟨(h_s_w z1 (mem_union_right _ (hCsub hz1C)) w1 hw1L2).symm,
            (h_s_w z2 (mem_union_right _ (hCsub hz2C)) w1 hw1L2).symm, hw12,
            (h_s_w y (mem_union_right _ (hBsub hyB)) w1 hw1L2).symm,
            (h_s_w b (mem_union_left _ hb0) w1 hw1L2).symm⟩,
          ⟨hz, h_s_w z1 (mem_union_right _ (hCsub hz1C)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hBC) hyB (h ▸ hz1C)),
            (h_r_l1 b hb0 z1 (hCsub hz1C)).symm⟩,
          ⟨h_s_w z2 (mem_union_right _ (hCsub hz2C)) w2 hw2L2,
            (fun h => (Finset.disjoint_left.mp hBC) hyB (h ▸ hz2C)),
            (h_r_l1 b hb0 z2 (hCsub hz2C)).symm⟩,
          ⟨(h_s_w y (mem_union_right _ (hBsub hyB)) w2 hw2L2).symm,
            (h_s_w b (mem_union_left _ hb0) w2 hw2L2).symm⟩,
          (h_r_l1 b hb0 y (hBsub hyB)).symm⟩
      exact hno8 (cycle8_of_adj hnd (hA_adj x hxA) hw1x.symm hw1z1 hzz hw2z2.symm hw2y (hB_adj y hyB).symm hab.symm)
  let L3_Z : Finset W := L3.filter (fun t => ∃ w ∈ L2_Z, H.Adj t w)
  let L3_XY : Finset W := L3.filter (fun t => ∃ w ∈ L2_XY, H.Adj t w)
  have hL3_disj : Disjoint L3_Z L3_XY := by
    rw [Finset.disjoint_left]
    intro t htZ htXY
    obtain ⟨htL3, wZ, hwZ, htwZ⟩ := mem_filter.mp htZ
    obtain ⟨_, wXY, hwXY, htwXY⟩ := mem_filter.mp htXY
    have hwZL2 : wZ ∈ L2 := (mem_filter.mp hwZ).1
    have hwXYL2 : wXY ∈ L2 := (mem_sdiff.mp hwXY).1
    have hne_w : wXY ≠ wZ := fun h => (mem_sdiff.mp hwXY).2 (h ▸ hwZ)
    obtain ⟨_, z, hzC, hwZz⟩ := mem_filter.mp hwZ
    obtain ⟨p, hpL1, hwXYp⟩ := hL2_par wXY hwXYL2
    have hp_notC : p ∉ C := fun h => (mem_sdiff.mp hwXY).2 (mem_filter.mpr ⟨hwXYL2, p, h, hwXYp⟩)
    rw [hL1_eq] at hpL1
    rcases mem_union.mp hpL1 with hpAB | hpC
    · rcases mem_union.mp hpAB with hpA | hpB
      · exact hcross t (mem_union_right _ htL3) wXY wZ p z hwXYL2 hwZL2 hne_w htwXY htwZ
          (hAsub hpA) (hCsub hzC) hwXYp hwZz (Or.inr (Or.inl ⟨hpA, hzC⟩))
      · exact hcross t (mem_union_right _ htL3) wXY wZ p z hwXYL2 hwZL2 hne_w htwXY htwZ
          (hBsub hpB) (hCsub hzC) hwXYp hwZz (Or.inr (Or.inr ⟨hpB, hzC⟩))
    · exact hp_notC hpC
  have hL3_sum : L3_Z.card + L3_XY.card ≤ L3.card := by
    rw [← Finset.card_union_of_disjoint hL3_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let M_XY : Finset W := L2_XY ∩ M
  let S1_XY : Finset W := L2_XY \ M
  have hL2XY_eq : M_XY ∪ S1_XY = L2_XY := by
    dsimp only [M_XY, S1_XY]; rw [Finset.union_comm]; exact Finset.sdiff_union_inter L2_XY M
  have hMXY_eq : M_XY = M_AB := by
    ext w
    rw [hMAB_eq]
    simp only [M_XY, L2_XY, L2_Z, mem_inter, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨hwL2, hnotZ⟩, hwM⟩
      have hnot3 : w ∉ M3 := by
        intro hw3
        have hd3 := (mem_filter.mp (hM3_eq ▸ hw3)).2
        have hsp := hL1_deg_split w
        have hA1 := hle1_A w hwL2; have hB1 := hle1_B w hwL2
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ C).card)
        exact hnotZ ⟨hwL2, z, (mem_inter.mp hz).2, (H.mem_neighborFinset w z).mp (mem_inter.mp hz).1⟩
      have hw2 : w ∈ M2 := by
        rw [hM_eq_M23] at hwM; rcases mem_union.mp hwM with h | h; exact h; exact (hnot3 h).elim
      rcases hM_two w hwM with h | ⟨_, z, hzC, hwz⟩ | ⟨_, z, hzC, hwz⟩
      · exact ⟨hw2, h⟩
      · exact (hnotZ ⟨hwL2, z, hzC, hwz⟩).elim
      · exact (hnotZ ⟨hwL2, z, hzC, hwz⟩).elim
    · rintro ⟨hw2, hA, hB⟩
      have hwL2 : w ∈ L2 := (mem_filter.mp (hM2_eq ▸ hw2)).1
      have hwM : w ∈ M := by rw [hM_eq_M23]; exact mem_union_left _ hw2
      refine ⟨⟨hwL2, fun ⟨_, z, hzC, hwz⟩ => ?_⟩, hwM⟩
      have hd2 := (mem_filter.mp (hM2_eq ▸ hw2)).2
      have hsp := hL1_deg_split w
      obtain ⟨x, hxA, hwx⟩ := hA; obtain ⟨y, hyB, hwy⟩ := hB
      have pA : 1 ≤ (H.neighborFinset w ∩ A).card :=
        Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hxA⟩⟩
      have pB : 1 ≤ (H.neighborFinset w ∩ B).card :=
        Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hyB⟩⟩
      have pC : 1 ≤ (H.neighborFinset w ∩ C).card :=
        Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
      omega
  have hL2XY_nbr_eq : ∀ u ∈ L2_XY, H.neighborFinset u ∩ L2 = H.neighborFinset u ∩ L2_XY := by
    intro u hu; ext w; simp only [mem_inter, H.mem_neighborFinset]
    exact ⟨fun ⟨huw, hwL2⟩ => ⟨huw, mem_sdiff.mpr ⟨hwL2, fun hwZ => hno_edge_XY_Z u hu w hwZ huw⟩⟩,
      fun ⟨huw, hwXY⟩ => ⟨huw, (mem_sdiff.mp hwXY).1⟩⟩
  have hL2XY_L3_eq : ∀ u ∈ L2_XY, H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_XY := by
    intro u hu; ext t; simp only [mem_inter, L3_XY, mem_filter, H.mem_neighborFinset]
    exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, hu, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
  have hL3XY_bound : 2 * M_XY.card + S1_XY.card ≤ 2 * L3_XY.card := by
    refine master_multiport_bound H M_XY S1_XY L3_XY
      (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right) ?_ ?_ ?_ ?_
    · intro w hw
      rw [hL2XY_eq]
      have hwXY : w ∈ L2_XY := (mem_inter.mp hw).1
      have hwL2 : w ∈ L2 := (mem_sdiff.mp hwXY).1
      have hwM2 : w ∈ M2 := (mem_filter.mp (hMAB_eq ▸ (hMXY_eq ▸ hw))).1
      rw [← hL2XY_nbr_eq w hwXY, ← hL2XY_L3_eq w hwXY]
      have htot := hL2_nbrs_split w hwL2
      have hd2 := (mem_filter.mp (hM2_eq ▸ hwM2)).2
      omega
    · intro u hu
      rw [hL2XY_eq]
      have huXY : u ∈ L2_XY := (mem_sdiff.mp hu).1
      have huL2 : u ∈ L2 := (mem_sdiff.mp huXY).1
      have hu_notM : u ∉ M := (mem_sdiff.mp hu).2
      rw [← hL2XY_nbr_eq u huXY, ← hL2XY_L3_eq u huXY]
      have htot := hL2_nbrs_split u huL2
      have hb := hL2_degL1_bounds u huL2
      have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
      omega
    · intro u hu
      rw [hL2XY_eq] at hu ⊢
      have hu23 : u ∈ L2 ∪ L3 := by
        rcases mem_union.mp hu with h1 | h2
        · exact mem_union_left _ (mem_sdiff.mp h1).1
        · exact mem_union_right _ (mem_filter.mp h2).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
        (hdeg_L2_le2 u hu23)
    · intro u hu w hw huw
      rw [hL2XY_eq] at hu ⊢
      have hu23 : u ∈ L2 ∪ L3 := by
        rcases mem_union.mp hu with h1 | h2
        · exact mem_union_left _ (mem_sdiff.mp h1).1
        · exact mem_union_right _ (mem_filter.mp h2).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
        (hmrule_L2 u hu23 w (mem_inter.mp hw).2 huw)
  let M_Z : Finset W := L2_Z ∩ M
  let S1_Z : Finset W := L2_Z \ M
  have hL2Z_split : M_Z.card + S1_Z.card = 4 := by
    have h1 : M_Z ∪ S1_Z = L2_Z := by
      dsimp only [M_Z, S1_Z]; rw [Finset.union_comm]; exact Finset.sdiff_union_inter L2_Z M
    rw [← hL2Z_card, ← h1]
    exact (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)).symm
  have hM_split_Z_XY : M.card = M_Z.card + M_XY.card := by
    have h1 : M_Z ∪ M_XY = M := by
      ext w; simp only [M_Z, M_XY, L2_XY, mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hz : w ∈ L2_Z
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨⟨hM_sub h, hz⟩, h⟩
    rw [← h1]
    exact Finset.card_union_of_disjoint
      ((Finset.disjoint_sdiff : Disjoint L2_Z L2_XY).mono Finset.inter_subset_left Finset.inter_subset_left)
  have hS1Z_degL2_le1 : ∀ u ∈ S1_Z, (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu
    obtain ⟨huZ, _⟩ := mem_sdiff.mp hu
    obtain ⟨huL2, zu, hzuC, huzu⟩ := mem_filter.mp huZ
    have hsub : H.neighborFinset u ∩ L2 ⊆ (H.neighborFinset zu ∩ L2).erase u := by
      intro v hv
      obtain ⟨huv_m, hvL2⟩ := mem_inter.mp hv
      have huv : H.Adj u v := (H.mem_neighborFinset u v).mp huv_m
      have hvZ : v ∈ L2_Z := by
        by_contra hnotZ; exact hno_edge_XY_Z v (mem_sdiff.mpr ⟨hvL2, hnotZ⟩) u huZ huv.symm
      obtain ⟨_, zv, hzvC, hvzv⟩ := mem_filter.mp hvZ
      have hzeq : zv = zu := by
        by_contra hne_z
        rw [hC_eq] at hzuC hzvC; simp only [mem_insert, mem_singleton] at hzuC hzvC
        rcases hzuC with rfl | rfl <;> rcases hzvC with rfl | rfl
        · exact hne_z rfl
        · exact hno_edge_c1_c2 u huL2 v hvL2 huzu hvzv huv
        · exact hno_edge_c1_c2 v hvL2 u huL2 hvzv huzu huv.symm
        · exact hne_z rfl
      exact mem_erase.mpr ⟨(H.ne_of_adj huv).symm,
        mem_inter.mpr ⟨(H.mem_neighborFinset zu v).mpr (hzeq ▸ hvzv.symm), hvL2⟩⟩
    have hcard := Finset.card_le_card hsub
    have hu_in : u ∈ H.neighborFinset zu ∩ L2 :=
      mem_inter.mpr ⟨(H.mem_neighborFinset zu u).mpr huzu.symm, huL2⟩
    rw [card_erase_of_mem hu_in, hdeg_C_L2 zu hzuC] at hcard; omega
  have hS1Z_degL3_ge2 : ∀ u ∈ S1_Z, 2 ≤ (H.neighborFinset u ∩ L3_Z).card := by
    intro u hu
    have huZ : u ∈ L2_Z := (mem_sdiff.mp hu).1
    have huL2 : u ∈ L2 := (mem_filter.mp huZ).1
    have hu_notM : u ∉ M := (mem_sdiff.mp hu).2
    have hL3_eq : H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_Z := by
      ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
      exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, huZ, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
    rw [← hL3_eq]
    have htot := hL2_nbrs_split u huL2; have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    have hle1 := hS1Z_degL2_le1 u hu; omega
  have hS1Z_degL3_eq3_of_sibM : ∀ z ∈ C, ∀ w ∈ M_Z, ∀ u ∈ S1_Z,
      H.Adj z w → H.Adj z u → (H.neighborFinset u ∩ L3_Z).card = 3 := by
    intro z hzC w hwM u huS hzw hzu
    have huZ : u ∈ L2_Z := (mem_sdiff.mp huS).1
    have huL2 : u ∈ L2 := (mem_filter.mp huZ).1
    have hwZ : w ∈ L2_Z := (mem_inter.mp hwM).1
    have hwL2 : w ∈ L2 := (mem_filter.mp hwZ).1
    have huw_ne : u ≠ w := fun h => (mem_sdiff.mp huS).2 (h ▸ (mem_inter.mp hwM).2)
    have hpair : H.neighborFinset z ∩ L2 = {w, u} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z w).mpr hzw, hwL2⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z u).mpr hzu, huL2⟩
      · rw [hdeg_C_L2 z hzC, card_pair huw_ne.symm]
    have hdeg0 : (H.neighborFinset u ∩ L2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨huv_m, hvL2⟩ := mem_inter.mp hv
      have huv : H.Adj u v := (H.mem_neighborFinset u v).mp huv_m
      have hvZ : v ∈ L2_Z := by
        by_contra hnotZ; exact hno_edge_XY_Z v (mem_sdiff.mpr ⟨hvL2, hnotZ⟩) u huZ huv.symm
      obtain ⟨_, zv, hzvC, hvzv⟩ := mem_filter.mp hvZ
      have hzeq : zv = z := by
        by_contra hne_z
        rw [hC_eq] at hzC hzvC; simp only [mem_insert, mem_singleton] at hzC hzvC
        rcases hzC with rfl | rfl <;> rcases hzvC with rfl | rfl
        · exact hne_z rfl
        · exact hno_edge_c1_c2 u huL2 v hvL2 hzu.symm hvzv huv
        · exact hno_edge_c1_c2 v hvL2 u huL2 hvzv hzu.symm huv.symm
        · exact hne_z rfl
      have hv_in : v ∈ ({w, u} : Finset W) := by
        rw [← hpair]; exact mem_inter.mpr ⟨(H.mem_neighborFinset z v).mpr (hzeq ▸ hvzv.symm), hvL2⟩
      simp only [mem_insert, mem_singleton] at hv_in
      rcases hv_in with hv_in | hv_in
      · have hw0 := hmport_Z_deg0 w hwM
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hw0
        exact hw0 u (mem_inter.mpr ⟨(H.mem_neighborFinset w u).mpr (hv_in ▸ huv).symm, huL2⟩)
      · exact H.loopless.irrefl u (hv_in ▸ huv)
    have hL3_eq : H.neighborFinset u ∩ L3 = H.neighborFinset u ∩ L3_Z := by
      ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
      exact ⟨fun ⟨hut, htL3⟩ => ⟨hut, htL3, u, huZ, hut.symm⟩, fun ⟨hut, htL3, _⟩ => ⟨hut, htL3⟩⟩
    rw [← hL3_eq]
    have htot := hL2_nbrs_split u huL2; have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => (mem_sdiff.mp huS).2 (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    omega
  let L3_ZM : Finset W := L3_Z.filter (fun t => ∃ w ∈ M_Z, H.Adj t w)
  let L3_ZS : Finset W := L3_Z \ L3_ZM
  have hL3Z_part : L3_ZM.card + L3_ZS.card = L3_Z.card := by
    simpa [L3_ZS, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M_Z, H.Adj t w) L3_Z)
  have hL3ZM_card : L3_ZM.card = ∑ w ∈ M_Z, (H.neighborFinset w ∩ L3_Z).card := by
    rw [double_count_adj H M_Z L3_Z]
    have hdisj : Disjoint L3_ZM L3_ZS := Finset.disjoint_sdiff
    have hunion : L3_ZM ∪ L3_ZS = L3_Z := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M_Z).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h1 : ∀ t ∈ L3_ZM, (H.neighborFinset t ∩ M_Z).card = 1 := by
      intro t ht
      obtain ⟨htZ, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ (mem_filter.mp htZ).1) w (mem_inter.mp hwM).2 htw
      have hsub : H.neighborFinset t ∩ M_Z ⊆ H.neighborFinset t ∩ L2 :=
        Finset.inter_subset_inter_left (Finset.inter_subset_right.trans hM_sub)
      have hge1 := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
      have := Finset.card_le_card hsub; omega
    have h0 : ∀ t ∈ L3_ZS, (H.neighborFinset t ∩ M_Z).card = 0 := by
      intro t ht; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, w, (mem_inter.mp hw).2,
        (H.mem_neighborFinset t w).mp (mem_inter.mp hw).1⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
  have hL3ZS_bound : ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card ≤ 2 * L3_ZS.card := by
    rw [double_count_adj H S1_Z L3_Z]
    have hdisj : Disjoint L3_ZM L3_ZS := Finset.disjoint_sdiff
    have hunion : L3_ZM ∪ L3_ZS = L3_Z := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1_Z).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h0 : ∀ t ∈ L3_ZM, (H.neighborFinset t ∩ S1_Z).card = 0 := by
      intro t ht
      obtain ⟨htZ, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ (mem_filter.mp htZ).1) w (mem_inter.mp hwM).2 htw
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨htu_m, huS⟩ := mem_inter.mp hu
      have huw : u ≠ w := fun h => (mem_sdiff.mp huS).2 (h ▸ (mem_inter.mp hwM).2)
      have hpair_sub : ({w, u} : Finset W) ⊆ H.neighborFinset t ∩ L2 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hM_sub (mem_inter.mp hwM).2⟩
        · rw [hv]; exact mem_inter.mpr ⟨htu_m, (mem_filter.mp (mem_sdiff.mp huS).1).1⟩
      have := Finset.card_le_card hpair_sub; rw [card_pair huw.symm] at this; omega
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_ZS, (H.neighborFinset t ∩ S1_Z).card
        ≤ ∑ _t ∈ L3_ZS, 2 := Finset.sum_le_sum fun t ht => by
          have htL3 : t ∈ L3 := (mem_filter.mp (mem_sdiff.mp ht).1).1
          have hsub : H.neighborFinset t ∩ S1_Z ⊆ H.neighborFinset t ∩ L2 :=
            Finset.inter_subset_inter_left (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
          exact (Finset.card_le_card hsub).trans (hdeg_L2_le2 t (mem_union_right _ htL3))
      _ = 2 * L3_ZS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases hM3_ne : M3.Nonempty
  · obtain ⟨w0, hw0⟩ := hM3_ne
    have hM_eq_w0 : M = {w0} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw => h3port_iso w0 hw0 w hw, fun h => h ▸ (by rw [hM_eq_M23]; exact mem_union_right _ hw0)⟩
    have hM3_card : M3.card = 1 := by
      have hle := Finset.card_le_card (show M3 ⊆ M by rw [hM_eq_M23]; exact Finset.subset_union_right)
      rw [hM_eq_w0, card_singleton] at hle
      have hge := Finset.card_pos.mpr ⟨w0, hw0⟩; omega
    have hM2_card : M2.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      omega
    have hL2_card : L2.card = 14 := by omega
    have hw0_L2 : w0 ∈ L2 := (mem_filter.mp (hM3_eq ▸ hw0)).1
    have hw0_degC : (H.neighborFinset w0 ∩ C).card = 1 := by
      have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2
      have hsp := hL1_deg_split w0
      have hA1 := hle1_A w0 hw0_L2; have hB1 := hle1_B w0 hw0_L2; have hC1 := hle1_C w0 hw0_L2; omega
    obtain ⟨z0, hz0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card)
    have hz0C : z0 ∈ C := (mem_inter.mp hz0_in).2
    have hw0z0 : H.Adj w0 z0 := (H.mem_neighborFinset w0 z0).mp (mem_inter.mp hz0_in).1
    have hw0_Z : w0 ∈ L2_Z := mem_filter.mpr ⟨hw0_L2, z0, hz0C, hw0z0⟩
    have hMZ_eq : M_Z = {w0} := by
      ext w; simp only [M_Z, mem_inter, hM_eq_w0, mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hw0_Z, h⟩⟩
    have hMXY_card : M_XY.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      have : M_Z.card = 1 := by rw [hMZ_eq, card_singleton]
      omega
    have hL2XY_card : L2_XY.card = 10 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ z ∈ C, H.Adj w z) L2)
      change L2_XY.card + L2_Z.card = L2.card at this; omega
    have hS1XY_card : S1_XY.card = 10 := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right : Disjoint M_XY S1_XY)
      rw [hL2XY_eq] at h1; omega
    have hL3ZM_1 : L3_ZM.card = 1 := by
      rw [hL3ZM_card, hMZ_eq, Finset.sum_singleton]
      have hL3_eq : H.neighborFinset w0 ∩ L3 = H.neighborFinset w0 ∩ L3_Z := by
        ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
        exact ⟨fun ⟨ht1, ht2⟩ => ⟨ht1, ht2, w0, hw0_Z, ht1.symm⟩, fun ⟨ht1, ht2, _⟩ => ⟨ht1, ht2⟩⟩
      rw [← hL3_eq]
      have htot := hL2_nbrs_split w0 hw0_L2
      have h0 := hmport_Z_deg0 w0 (by change w0 ∈ M_Z; rw [hMZ_eq]; simp)
      have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2; omega
    have hw0_in_z0 : w0 ∈ H.neighborFinset z0 ∩ L2 :=
      mem_inter.mpr ⟨(H.mem_neighborFinset z0 w0).mpr hw0z0.symm, hw0_L2⟩
    obtain ⟨u0, hu0_er⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem hw0_in_z0, hdeg_C_L2 z0 hz0C]; omega : 0 < ((H.neighborFinset z0 ∩ L2).erase w0).card)
    obtain ⟨hu0_ne, hu0_in⟩ := mem_erase.mp hu0_er
    obtain ⟨hz0u0_m, hu0L2⟩ := mem_inter.mp hu0_in
    have hz0u0 : H.Adj z0 u0 := (H.mem_neighborFinset z0 u0).mp hz0u0_m
    have hu0_S1Z : u0 ∈ S1_Z :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu0L2, z0, hz0C, hz0u0.symm⟩, by rw [hM_eq_w0, mem_singleton]; exact hu0_ne⟩
    have hu0_deg3 := hS1Z_degL3_eq3_of_sibM z0 hz0C w0 (by rw [hMZ_eq]; simp) u0 hu0_S1Z hw0z0.symm hz0u0
    have hS1Z_sum_ge7 : 7 ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := by
      rw [← Finset.add_sum_erase _ _ hu0_S1Z, hu0_deg3]
      have hrest : 2 * (S1_Z.erase u0).card ≤ ∑ u ∈ S1_Z.erase u0, (H.neighborFinset u ∩ L3_Z).card := by
        calc 2 * (S1_Z.erase u0).card = ∑ _u ∈ S1_Z.erase u0, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ S1_Z.erase u0, (H.neighborFinset u ∩ L3_Z).card :=
            Finset.sum_le_sum fun u hu => hS1Z_degL3_ge2 u (mem_of_mem_erase hu)
      have hMZ1 : M_Z.card = 1 := by rw [hMZ_eq, card_singleton]
      have her : (S1_Z.erase u0).card = 2 := by rw [card_erase_of_mem hu0_S1Z]; omega
      omega
    have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
    rw [hS0123_card] at hle_univ; omega
  · have hM3_card : M3.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hM3_ne)
    have hM_eq_M2 : M = M2 := by
      rw [hM_eq_M23, Finset.not_nonempty_iff_eq_empty.mp hM3_ne, Finset.union_empty]
    have hMZ_card_le2 : M_Z.card ≤ 2 := by
      have hMZ_eq_ACBC : M_Z.card = M_AC.card + M_BC.card := by
        have : M.card = M2.card := by rw [hM_eq_M2]
        rw [hMXY_eq] at hM_split_Z_XY; omega
      by_cases hAC_ne : M_AC.Nonempty
      · have hBC0 : M_BC.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun h => hno_both_AC_BC ⟨hAC_ne, h⟩))
        omega
      · have hAC0 : M_AC.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAC_ne)
        omega
    have hMXY_card_le2 : M_XY.card ≤ 2 := by rw [hMXY_eq]; exact hAB_b.1
    have hL2_card : L2.card + M_Z.card + M_XY.card = 16 := by
      have : M.card = M2.card := by rw [hM_eq_M2]
      omega
    have hS1XY_card : S1_XY.card + M_Z.card + 2 * M_XY.card = 12 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ z ∈ C, H.Adj w z) L2)
      change L2_XY.card + L2_Z.card = L2.card at h1
      have h2 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right : Disjoint M_XY S1_XY)
      rw [hL2XY_eq] at h2; omega
    have hL3ZM_eq : L3_ZM.card = 2 * M_Z.card := by
      rw [hL3ZM_card]
      have hterm : ∀ w ∈ M_Z, (H.neighborFinset w ∩ L3_Z).card = 2 := by
        intro w hw
        have hwZ : w ∈ L2_Z := (mem_inter.mp hw).1
        have hwL2 : w ∈ L2 := (mem_filter.mp hwZ).1
        have hw2 : w ∈ M2 := hM_eq_M2 ▸ (mem_inter.mp hw).2
        have hL3_eq : H.neighborFinset w ∩ L3 = H.neighborFinset w ∩ L3_Z := by
          ext t; simp only [mem_inter, L3_Z, mem_filter, H.mem_neighborFinset]
          exact ⟨fun ⟨ht1, ht2⟩ => ⟨ht1, ht2, w, hwZ, ht1.symm⟩, fun ⟨ht1, ht2, _⟩ => ⟨ht1, ht2⟩⟩
        rw [← hL3_eq]
        have htot := hL2_nbrs_split w hwL2
        have h0 := hmport_Z_deg0 w hw
        have hd2 := (mem_filter.mp (hM2_eq ▸ hw2)).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    by_cases hboth2 : M_Z.card = 2 ∧ M_XY.card = 2
    · obtain ⟨hMZ2, hMXY2⟩ := hboth2
      have hVAB3 : 3 ≤ V_AB.card := by
        have := hAB_b.2 (Finset.card_pos.mp (by rw [← hMXY_eq]; omega))
        rw [← hMXY_eq] at this; omega
      have hZ_split : (H.neighborFinset c1 ∩ M_Z).card = 1 ∧ (H.neighborFinset c2 ∩ M_Z).card = 1 := by
        have hV_MZ_C : ∀ (X : Finset W) (M_XC V_XC : Finset W),
            (X = A ∧ M_XC = M_AC ∧ V_XC = V_AC) ∨ (X = B ∧ M_XC = M_BC ∧ V_XC = V_BC) →
            M_XC.card = 2 →
            (H.neighborFinset c1 ∩ M_Z).card = 1 ∧ (H.neighborFinset c2 ∩ M_Z).card = 1 := by
          intro X M_XC V_XC hcase hcard2
          have hVXC3 : 3 ≤ V_XC.card := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · have := hAC_b.2 (Finset.card_pos.mp (by omega)); omega
            · have := hBC_b.2 (Finset.card_pos.mp (by omega)); omega
          have hVXC_disj_AB : Disjoint V_AB V_XC := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hV_disj_AB_AC
            · exact hV_disj_AB_BC
          have hVXC_sub : V_XC ⊆ X ∪ C := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rw [hVAC_eq]; exact Finset.filter_subset _ _
            · rw [hVBC_eq]; exact Finset.filter_subset _ _
          have hX_sub_AB : X ⊆ A ∪ B := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact Finset.subset_union_left
            · exact Finset.subset_union_right
          have hXC_disj : Disjoint X C := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hAC
            · exact hBC
          have hVXC_X_le1 : (V_XC ∩ X).card ≤ 1 := by
            have hsub : V_AB ∪ (V_XC ∩ X) ⊆ A ∪ B :=
              Finset.union_subset (hVAB_eq ▸ Finset.filter_subset _ _) (Finset.inter_subset_right.trans hX_sub_AB)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint (hVXC_disj_AB.mono_right Finset.inter_subset_left)] at hle
            rw [Finset.card_union_of_disjoint hAB, hAc, hBc] at hle; omega
          have hVXC_C_eq2 : (V_XC ∩ C).card = 2 := by
            have hun : V_XC = (V_XC ∩ X) ∪ (V_XC ∩ C) := by
              rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hVXC_sub]
            have hcard_un := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint (hXC_disj.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard_un
            have hle2 : (V_XC ∩ C).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hCc])
            omega
          have hVXC_C_eq : V_XC ∩ C = C :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCc, hVXC_C_eq2])
          have hMXC_sub_MZ : M_XC ⊆ M_Z := by
            intro w hw
            have ⟨hw2, z, hzC, hwz⟩ : w ∈ M2 ∧ ∃ z ∈ C, H.Adj w z := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hMAC_eq] at hw; exact ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩
              · rw [hMBC_eq] at hw; exact ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hM2_eq ▸ hw2)).1, z, hzC, hwz⟩, hM_eq_M2 ▸ hw2⟩
          have hge_c1 : 1 ≤ (H.neighborFinset c1 ∩ M_Z).card := by
            have hc1_in : c1 ∈ V_XC := (mem_inter.mp (hVXC_C_eq.symm ▸ hc1C)).1
            have ⟨w, hw, hwc1⟩ : ∃ w ∈ M_XC, H.Adj w c1 := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hVAC_eq] at hc1_in; exact (mem_filter.mp hc1_in).2
              · rw [hVBC_eq] at hc1_in; exact (mem_filter.mp hc1_in).2
            exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset c1 w).mpr hwc1.symm, hMXC_sub_MZ hw⟩⟩
          have hge_c2 : 1 ≤ (H.neighborFinset c2 ∩ M_Z).card := by
            have hc2_in : c2 ∈ V_XC := (mem_inter.mp (hVXC_C_eq.symm ▸ hc2C)).1
            have ⟨w, hw, hwc2⟩ : ∃ w ∈ M_XC, H.Adj w c2 := by
              rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · rw [hVAC_eq] at hc2_in; exact (mem_filter.mp hc2_in).2
              · rw [hVBC_eq] at hc2_in; exact (mem_filter.mp hc2_in).2
            exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset c2 w).mpr hwc2.symm, hMXC_sub_MZ hw⟩⟩
          have hsum_MZ : (H.neighborFinset c1 ∩ M_Z).card + (H.neighborFinset c2 ∩ M_Z).card = 2 := by
            have h1 : ∑ z ∈ C, (H.neighborFinset z ∩ M_Z).card =
                (H.neighborFinset c1 ∩ M_Z).card + (H.neighborFinset c2 ∩ M_Z).card := by
              rw [hC_eq, Finset.sum_pair hc12_ne]
            rw [← h1, double_count_adj H C M_Z]
            have hterm : ∀ w ∈ M_Z, (H.neighborFinset w ∩ C).card = 1 := by
              intro w hw
              obtain ⟨hwL2, z, hzC, hwz⟩ := mem_filter.mp (mem_inter.mp hw).1
              have hge := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
              have hle := hle1_C w hwL2; omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one, hMZ2]
          omega
        have hMZ_eq_ACBC : M_Z.card = M_AC.card + M_BC.card := by
          have : M.card = M2.card := by rw [hM_eq_M2]
          rw [hMXY_eq] at hM_split_Z_XY; omega
        by_cases hAC_ne : M_AC.Nonempty
        · have hBC0 : M_BC.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun h => hno_both_AC_BC ⟨hAC_ne, h⟩))
          exact hV_MZ_C A M_AC V_AC (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
        · have hAC0 : M_AC.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAC_ne)
          exact hV_MZ_C B M_BC V_BC (Or.inr ⟨rfl, rfl, rfl⟩) (by omega)
      have hS1Z_all3 : ∀ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card = 3 := by
        intro u hu
        obtain ⟨huZ, _⟩ := mem_sdiff.mp hu
        obtain ⟨_, z, hzC, huz⟩ := mem_filter.mp huZ
        have hpos : 0 < (H.neighborFinset z ∩ M_Z).card := by
          rw [hC_eq] at hzC; simp only [mem_insert, mem_singleton] at hzC
          rcases hzC with rfl | rfl <;> omega
        obtain ⟨w, hw_in⟩ := Finset.card_pos.mp hpos
        obtain ⟨hzw_m, hwM⟩ := mem_inter.mp hw_in
        exact hS1Z_degL3_eq3_of_sibM z hzC w hwM u hu ((H.mem_neighborFinset z w).mp hzw_m) huz.symm
      have hS1Z_sum6 : ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card = 6 := by
        rw [Finset.sum_congr rfl hS1Z_all3, Finset.sum_const, smul_eq_mul]; omega
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
    · have hS1Z_sum : 2 * S1_Z.card ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := by
        calc 2 * S1_Z.card = ∑ _u ∈ S1_Z, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ S1_Z, (H.neighborFinset u ∩ L3_Z).card := Finset.sum_le_sum hS1Z_degL3_ge2
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
private lemma star_leaf_deg_le1
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 M : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    {r1 r2 r3 p1 p2 : W} {P1 P2 P3 M12 M13 : Finset W}
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hP1sub : P1 ⊆ L1) (hP2sub : P2 ⊆ L1) (hP3sub : P3 ⊆ L1)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (hP1_eq : P1 = {p1, p2}) (hP3_pos : 0 < P3.card)
    (hL1_un : P1 ∪ P2 ∪ P3 = L1)
    (aP1 : ∀ x ∈ P1, H.Adj r1 x) (aP2 : ∀ y ∈ P2, H.Adj r2 y) (aP3 : ∀ z ∈ P3, H.Adj r3 z)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2)
    (hM12_sub : M12 ⊆ M) (hM13_sub : M13 ⊆ M) (hM_sub : M ⊆ L2)
    (hex_P2 : ∀ y ∈ P2, ∃ w ∈ M12, H.Adj w p1 ∧ H.Adj w y)
    (hex_P3 : ∀ z ∈ P3, ∃ w ∈ M13, H.Adj w p2 ∧ H.Adj w z)
    (hmrule_L2 : ∀ u ∈ L2, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1)
    {u r : W} (huL2 : u ∈ L2) (hrP2 : r ∈ P2) (hur : H.Adj u r) :
    (H.neighborFinset u ∩ L2).card ≤ 1 := by
  classical
  have hp1_P1 : p1 ∈ P1 := by rw [hP1_eq]; simp
  have hp2_P1 : p2 ∈ P1 := by rw [hP1_eq]; simp
  have h_s_w : ∀ s ∈ L0 ∪ L1, ∀ w ∈ L2, s ≠ w := fun s hs w hw h => (Finset.disjoint_left.mp h012) hs (h ▸ hw)
  refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
  by_contra hv12
  have hv1L2 : v1 ∈ L2 := (mem_inter.mp hv1).2
  have hv2L2 : v2 ∈ L2 := (mem_inter.mp hv2).2
  have huv1 : H.Adj u v1 := (H.mem_neighborFinset u v1).mp (mem_inter.mp hv1).1
  have huv2 : H.Adj u v2 := (H.mem_neighborFinset u v2).mp (mem_inter.mp hv2).1
  have hnotM_of_adj : ∀ v, v ∈ H.neighborFinset u ∩ L2 → v ∉ M := by
    intro v hv hM
    have := hmrule_L2 u huL2 v hM ((H.mem_neighborFinset u v).mp (mem_inter.mp hv).1)
    have hsub : ({v1, v2} : Finset W) ⊆ H.neighborFinset u ∩ L2 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [card_pair hv12] at this; omega
  have hv1_notM : v1 ∉ M := hnotM_of_adj v1 hv1
  have hv2_notM : v2 ∉ M := hnotM_of_adj v2 hv2
  obtain ⟨q1, hq1L1, hv1q1⟩ := hL2_par v1 hv1L2
  obtain ⟨q2, hq2L1, hv2q2⟩ := hL2_par v2 hv2L2
  have hq12 : q1 ≠ q2 := by
    rintro rfl
    rcases hc4 v1 u v2 q1 huv1.symm huv2 hv2q2 hv1q1.symm with h | h
    · exact hv12 h
    · exact h_s_w q1 (mem_union_right _ hq1L1) u huL2 h.symm
  have hsec_eq : ∀ x ∈ L1, x ∈ P1 ∨ x ∈ P2 ∨ x ∈ P3 := by
    intro x hx; rw [← hL1_un] at hx
    rcases mem_union.mp hx with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hu_notS01 : u ∉ L0 ∪ L1 := fun h => (Finset.disjoint_left.mp h012) h huL2
  have hsame_P : (q1 ∈ P1 ∧ q2 ∈ P1) ∨ (q1 ∈ P2 ∧ q2 ∈ P2) ∨ (q1 ∈ P3 ∧ q2 ∈ P3) := by
    rcases hsec_eq q1 hq1L1 with h1 | h1 | h1 <;> rcases hsec_eq q2 hq2L1 with h2 | h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact (c8_cross_sector_step hno8 h01 h012 hr1 hr2 hr3 hr12 hr23 hr31 e23 e31
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d12) h1 (h ▸ h2)) (aP1 q1 h1) (aP2 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr1 hr3 hr2 hr31.symm hr23.symm hr12.symm e23.symm e12.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d13) h1 (h ▸ h2)) (aP1 q1 h1) (aP3 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr2 hr1 hr3 hr12.symm hr31.symm hr23.symm e31.symm e23.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d12) h2 (h ▸ h1)) (aP2 q1 h1) (aP1 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact (c8_cross_sector_step hno8 h01 h012 hr2 hr3 hr1 hr23 hr31 hr12 e31 e12
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d23) h1 (h ▸ h2)) (aP2 q1 h1) (aP3 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr3 hr1 hr2 hr31 hr12 hr23 e12 e23
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d13) h2 (h ▸ h1)) (aP3 q1 h1) (aP1 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact (c8_cross_sector_step hno8 h01 h012 hr3 hr2 hr1 hr23.symm hr12.symm hr31.symm e12.symm e31.symm
        hq1L1 hq2L1 (fun h => (Finset.disjoint_left.mp d23) h2 (h ▸ h1)) (aP3 q1 h1) (aP2 q2 h2)
        hv1L2 hv2L2 hv12 hu_notS01 huv1 huv2 hv1q1 hv2q2).elim
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hu_ne_of_M13 : ∀ z ∈ P3, ∀ w0 ∈ M13, H.Adj w0 p2 → H.Adj w0 z → u ≠ w0 := by
    intro z hz w0 hw0 hw0p2 hw0z heq
    subst heq
    have h2 := hM_deg2 u (hM13_sub hw0)
    have hsub3 : ({p2, z, r} : Finset W) ⊆ H.neighborFinset u ∩ L1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u p2).mpr hw0p2, hP1sub hp2_P1⟩
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u z).mpr hw0z, hP3sub hz⟩
      · rw [hx]; exact mem_inter.mpr ⟨(H.mem_neighborFinset u r).mpr hur, hP2sub hrP2⟩
    have hp2z : p2 ≠ z := fun h => (Finset.disjoint_left.mp d13) hp2_P1 (h ▸ hz)
    have hp2r : p2 ≠ r := fun h => (Finset.disjoint_left.mp d12) hp2_P1 (h ▸ hrP2)
    have hzr : z ≠ r := fun h => (Finset.disjoint_left.mp d23) hrP2 (h ▸ hz)
    have := Finset.card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hp2z, hp2r]), card_pair hzr] at this; omega
  rcases hsame_P with ⟨h1P1, h2P1⟩ | ⟨h1P2, h2P2⟩ | ⟨h1P3, _⟩
  · have ⟨v, hvL2, hv_notM, huv, hvp2⟩ : ∃ v ∈ L2, v ∉ M ∧ H.Adj u v ∧ H.Adj v p2 := by
      rw [hP1_eq] at h1P1 h2P1; simp only [mem_insert, mem_singleton] at h1P1 h2P1
      rcases h1P1 with rfl | rfl <;> rcases h2P1 with rfl | rfl
      · exact (hq12 rfl).elim
      · exact ⟨v2, hv2L2, hv2_notM, huv2, hv2q2⟩
      · exact ⟨v1, hv1L2, hv1_notM, huv1, hv1q1⟩
      · exact (hq12 rfl).elim
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hP3_pos
    obtain ⟨w0, hw0M13, hw0p2, hw0z0⟩ := hex_P3 z0 hz0
    exact c8_two_port_parent_iso hno8 h01 h012 hr3 hr2 hr23.symm e23.symm hP3sub hP1sub hP2sub
      d13.symm d23.symm hz0 hp2_P1 hrP2 (fun h => (Finset.disjoint_left.mp d12) hp2_P1 (h ▸ hrP2))
      (aP3 z0 hz0) (aP2 r hrP2) (hM_sub (hM13_sub hw0M13)) huL2 hvL2
      (hu_ne_of_M13 z0 hz0 w0 hw0M13 hw0p2 hw0z0) (fun h => hv_notM (h ▸ hM13_sub hw0M13))
      (H.ne_of_adj huv) hw0z0 hw0p2 hvp2 hur huv
  · have ⟨v, r', hr'P2, hr'r, hvL2, hv_notM, huv, hvr'⟩ :
        ∃ v r', r' ∈ P2 ∧ r' ≠ r ∧ v ∈ L2 ∧ v ∉ M ∧ H.Adj u v ∧ H.Adj v r' := by
      by_cases h1 : q1 = r
      · exact ⟨v2, q2, h2P2, (h1 ▸ hq12).symm, hv2L2, hv2_notM, huv2, hv2q2⟩
      · exact ⟨v1, q1, h1P2, h1, hv1L2, hv1_notM, huv1, hv1q1⟩
    obtain ⟨w0, hw0M12, hw0p1, hw0r'⟩ := hex_P2 r' hr'P2
    have hu_ne_w0 : u ≠ w0 := by
      rintro rfl
      rcases hc4 r u r' r2 hur.symm hw0r' (aP2 r' hr'P2).symm (aP2 r hrP2) with h | h
      · exact hr'r h.symm
      · exact h_s_w r2 (mem_union_left _ hr2) u huL2 h.symm
    exact c8_two_port_parent_iso hno8 h01 h012 hr1 hr2 hr12 e12 hP1sub hP2sub hP2sub
      d12 d12 hp1_P1 hr'P2 hrP2 hr'r.symm
      (aP1 p1 hp1_P1) (aP2 r hrP2) (hM_sub (hM12_sub hw0M12)) huL2 hvL2
      hu_ne_w0 (fun h => hv_notM (h ▸ hM12_sub hw0M12)) (H.ne_of_adj huv) hw0p1 hw0r' hvr' hur huv
  · obtain ⟨w0, hw0M13, hw0p2, hw0q1⟩ := hex_P3 q1 h1P3
    exact c8_two_port_parent_iso hno8 h01 h012 hr1 hr2 hr12 e12 hP1sub hP3sub hP2sub
      d13 d12 hp2_P1 h1P3 hrP2 (fun h => (Finset.disjoint_left.mp d23) hrP2 (h ▸ h1P3))
      (aP1 p2 hp2_P1) (aP2 r hrP2) (hM_sub (hM13_sub hw0M13)) huL2 hv1L2
      (hu_ne_of_M13 q1 h1P3 w0 hw0M13 hw0p2 hw0q1) (fun h => hv1_notM (h ▸ hM13_sub hw0M13))
      (H.ne_of_adj huv1) hw0p2 hw0q1 hv1q1 hur huv1
private lemma iso_star_boost_ge10
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {L0 L1 L2 L3 M S1 : Finset W}
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    (hM_sub : M ⊆ L2) (hS1_eq : S1 = L2 \ M) (hM_c4 : M.card = 4) (hS1_c10 : S1.card = 10)
    (hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2)
    (hS1_deg1 : ∀ u ∈ S1, (H.neighborFinset u ∩ L1).card = 1)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1)
    (r1 r2 r3 : W) (P1 P2 P3 : Finset W)
    (hr1 : r1 ∈ L0) (hr2 : r2 ∈ L0) (hr3 : r3 ∈ L0)
    (hr12 : r1 ≠ r2) (hr23 : r2 ≠ r3) (hr31 : r3 ≠ r1)
    (e12 : H.Adj r1 r2) (e23 : H.Adj r2 r3) (e31 : H.Adj r3 r1)
    (hP1sub : P1 ⊆ L1) (hP2sub : P2 ⊆ L1) (hP3sub : P3 ⊆ L1)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (hP1c : P1.card = 2) (hP2c : P2.card = 2) (hP3c : P3.card = 2)
    (aP1 : ∀ x ∈ P1, H.Adj r1 x) (aP2 : ∀ y ∈ P2, H.Adj r2 y) (aP3 : ∀ z ∈ P3, H.Adj r3 z)
    (hdeg3 : ∀ x ∈ P2, (H.neighborFinset x ∩ L2).card = 3)
    (hL1_un : P1 ∪ P2 ∪ P3 = L1)
    (hM12_c : (M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ y ∈ P2, H.Adj w y))).card = 2)
    (hM13_c : (M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ z ∈ P3, H.Adj w z))).card = 2) :
    10 ≤ L3.card := by
  classical
  let M12 := M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ y ∈ P2, H.Adj w y))
  let M13 := M.filter (fun w => (∃ x ∈ P1, H.Adj w x) ∧ (∃ z ∈ P3, H.Adj w z))
  let V12 := (P1 ∪ P2).filter (fun u => ∃ w ∈ M12, H.Adj w u)
  let V13 := (P1 ∪ P3).filter (fun u => ∃ w ∈ M13, H.Adj w u)
  have hM12_disj_M13 : Disjoint M12 M13 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨hwM, ⟨x, hx1, hwx⟩, ⟨y, hy2, hwy⟩⟩ := mem_filter.mp h1
    obtain ⟨_, _, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp h2
    have hd2 := hM_deg2 w hwM
    have hxy : x ≠ y := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy2)
    have hxz : x ≠ z := fun h => (Finset.disjoint_left.mp d13) hx1 (h ▸ hz3)
    have hyz : y ≠ z := fun h => (Finset.disjoint_left.mp d23) hy2 (h ▸ hz3)
    have hsub3 : ({x, y, z} : Finset W) ⊆ H.neighborFinset w ∩ L1 := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hP1sub hx1⟩
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hP2sub hy2⟩
      · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hP3sub hz3⟩
    have := Finset.card_le_card hsub3
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz] at this; omega
  have hM_eq_1213 : M = M12 ∪ M13 := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    rw [Finset.card_union_of_disjoint hM12_disj_M13, hM12_c, hM13_c, hM_c4]
  have hV12_disj_V13 : Disjoint V12 V13 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨hu12, w1, hw1, hw1u⟩ := mem_filter.mp hu1
    obtain ⟨hu13, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM12_disj_M13) hw1 (h ▸ hw2)
    have hu1P : u ∈ P1 := by
      rcases mem_union.mp hu12 with h | h
      · exact h
      · rcases mem_union.mp hu13 with h1 | h3
        · exact h1
        · exact ((Finset.disjoint_left.mp d23) h h3).elim
    obtain ⟨hw1M, _, ⟨y, hy2, hw1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M, _, ⟨z, hz3, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 hr2 hr1 hr3 hr12.symm hr31.symm hr23.symm e12.symm e31.symm
      hP2sub hP1sub hP3sub d12.symm d23 d13 hy2 hu1P hz3 (aP2 y hy2) (aP3 z hz3)
      (hM_sub hw1M) (hM_sub hw2M) hw12 hw1y hw1u hw2u hw2z
  have hM12_card : M12.card = 2 := hM12_c
  have hM13_card : M13.card = 2 := hM13_c
  have hb12 := bip_twoport_bound H hc4 hno8 h01 h012 hM_sub r1 r2 P1 P2 hr1 hr2 hr12 hP1sub hP2sub d12 hP1c hP2c aP1 aP2
  have hb13 := bip_twoport_bound H hc4 hno8 h01 h012 hM_sub r1 r3 P1 P3 hr1 hr3 hr31.symm hP1sub hP3sub d13 hP1c hP3c aP1 aP3
  have hV12_ge3 : 3 ≤ V12.card := by
    have hpos : M12.Nonempty := Finset.card_pos.mp (by omega)
    have h := hb12.2 hpos
    change M12.card + 1 ≤ V12.card at h; omega
  have hV13_ge3 : 3 ≤ V13.card := by
    have hpos : M13.Nonempty := Finset.card_pos.mp (by omega)
    have h := hb13.2 hpos
    change M13.card + 1 ≤ V13.card at h; omega
  have hV12_P1_ge1 : 1 ≤ (V12 ∩ P1).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < M12.card)
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩⟩
  have hV13_P1_ge1 : 1 ≤ (V13 ∩ P1).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < M13.card)
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩⟩
  have hV_P1_sum : (V12 ∩ P1).card + (V13 ∩ P1).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint (hV12_disj_V13.mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by rw [hP1c])
  have hV12_P1_eq1 : (V12 ∩ P1).card = 1 := by omega
  have hV13_P1_eq1 : (V13 ∩ P1).card = 1 := by omega
  obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hV12_P1_eq1
  obtain ⟨p2, hp2_eq⟩ := Finset.card_eq_one.mp hV13_P1_eq1
  have hp1_in : p1 ∈ V12 ∩ P1 := by rw [hp1_eq]; simp
  have hp2_in : p2 ∈ V13 ∩ P1 := by rw [hp2_eq]; simp
  have hp1_P1 : p1 ∈ P1 := (mem_inter.mp hp1_in).2
  have hp2_P1 : p2 ∈ P1 := (mem_inter.mp hp2_in).2
  have hp12_ne : p1 ≠ p2 := fun h => (Finset.disjoint_left.mp hV12_disj_V13) (mem_inter.mp hp1_in).1 (h ▸ (mem_inter.mp hp2_in).1)
  have hP1_eq : P1 = {p1, p2} :=
    (Finset.eq_of_subset_of_card_le
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [hP1c, card_pair hp12_ne])).symm
  have hV12_P2_eq : V12 ∩ P2 = P2 := by
    have hun : V12 = (V12 ∩ P1) ∪ (V12 ∩ P2) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (d12.mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP2c]; omega)
  have hV13_P3_eq : V13 ∩ P3 = P3 := by
    have hun : V13 = (V13 ∩ P1) ∪ (V13 ∩ P3) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (d13.mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP3c]; omega)
  have hex_P2 : ∀ y ∈ P2, ∃ w ∈ M12, H.Adj w p1 ∧ H.Adj w y := by
    intro y hy
    have hyV : y ∈ V12 := (mem_inter.mp (hV12_P2_eq.symm ▸ hy)).1
    obtain ⟨_, w, hw, hwy⟩ := mem_filter.mp hyV
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    have hx_in : x ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩
    rw [hp1_eq, mem_singleton] at hx_in
    exact ⟨w, hw, hx_in ▸ hwx, hwy⟩
  have hex_P3 : ∀ z ∈ P3, ∃ w ∈ M13, H.Adj w p2 ∧ H.Adj w z := by
    intro z hz
    have hzV : z ∈ V13 := (mem_inter.mp (hV13_P3_eq.symm ▸ hz)).1
    obtain ⟨_, w, hw, hwz⟩ := mem_filter.mp hzV
    obtain ⟨_, ⟨x, hx1, hwx⟩, _⟩ := mem_filter.mp hw
    have hx_in : x ∈ V13 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w, hw, hwx⟩, hx1⟩
    rw [hp2_eq, mem_singleton] at hx_in
    exact ⟨w, hw, hx_in ▸ hwx, hwz⟩
  have hdeg_le1_P2 : ∀ u ∈ L2, ∀ r ∈ P2, H.Adj u r → (H.neighborFinset u ∩ L2).card ≤ 1 :=
    fun u hu r hr hur => star_leaf_deg_le1 H hc4 hno8 h01 h012 hr1 hr2 hr3 hr12 hr23 hr31 e12 e23 e31
      hP1sub hP2sub hP3sub d12 d13 d23 hP1_eq (by omega) hL1_un aP1 aP2 aP3 hL2_par hM_deg2
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hM_sub hex_P2 hex_P3
      (fun u' hu' w hw => hmrule_L2 u' (mem_union_left _ hu') w hw) hu hr hur
  have hdeg_le1_P3 : ∀ u ∈ L2, ∀ r ∈ P3, H.Adj u r → (H.neighborFinset u ∩ L2).card ≤ 1 := by
    intro u hu r hr hur
    have hP1_swap : P1 = {p2, p1} := by rw [hP1_eq, Finset.pair_comm]
    have hL1_swap : P1 ∪ P3 ∪ P2 = L1 := by
      rw [← hL1_un]; rw [Finset.union_assoc, Finset.union_comm P3 P2, ← Finset.union_assoc]
    exact star_leaf_deg_le1 H hc4 hno8 h01 h012 hr1 hr3 hr2 hr31.symm hr23.symm hr12.symm
      e31.symm e23.symm e12.symm hP1sub hP3sub hP2sub d13 d12 d23.symm hP1_swap (by omega) hL1_swap
      aP1 aP3 aP2 hL2_par hM_deg2 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hM_sub
      hex_P3 hex_P2 (fun u' hu' w hw => hmrule_L2 u' (mem_union_left _ hu') w hw) hu hr hur
  have hEM_ge4 : 4 ≤ ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := by
    calc 4 = ∑ _w ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hM_c4]
      _ ≤ ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := Finset.sum_le_sum fun w hw => by
        have hwL2 : w ∈ L2 := hM_sub hw
        have htot := hL2_nbrs_split w hwL2
        have hd2 := hM_deg2 w hw
        have hle1 : (H.neighborFinset w ∩ L2).card ≤ 1 := by
          rw [hM_eq_1213] at hw
          rcases mem_union.mp hw with h12 | h13
          · obtain ⟨_, _, ⟨y, hy2, hwy⟩⟩ := mem_filter.mp h12
            exact hdeg_le1_P2 w hwL2 y hy2 hwy
          · obtain ⟨_, _, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp h13
            exact hdeg_le1_P3 w hwL2 z hz3 hwz
        omega
  obtain ⟨y0, hy0P2⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
  have hy0_M_le1 : (H.neighborFinset y0 ∩ M).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
    obtain ⟨hyw1, hw1M⟩ := mem_inter.mp hw1
    obtain ⟨hyw2, hw2M⟩ := mem_inter.mp hw2
    have hnot13 : ∀ w ∈ M13, ¬ H.Adj y0 w := by
      intro w hw hwy
      obtain ⟨hwM, ⟨x, hx1, hwx⟩, ⟨z, hz3, hwz⟩⟩ := mem_filter.mp hw
      have hd2 := hM_deg2 w hwM
      have hsub3 : ({x, y0, z} : Finset W) ⊆ H.neighborFinset w ∩ L1 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hP1sub hx1⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w y0).mpr hwy.symm, hP2sub hy0P2⟩
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hP3sub hz3⟩
      have hxy : x ≠ y0 := fun h => (Finset.disjoint_left.mp d12) hx1 (h ▸ hy0P2)
      have hxz : x ≠ z := fun h => (Finset.disjoint_left.mp d13) hx1 (h ▸ hz3)
      have hyz : y0 ≠ z := fun h => (Finset.disjoint_left.mp d23) hy0P2 (h ▸ hz3)
      have := Finset.card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz] at this; omega
    have hw1_12 : w1 ∈ M12 := by
      rw [hM_eq_1213] at hw1M; rcases mem_union.mp hw1M with h | h
      · exact h
      · exact (hnot13 w1 h ((H.mem_neighborFinset y0 w1).mp hyw1)).elim
    have hw2_12 : w2 ∈ M12 := by
      rw [hM_eq_1213] at hw2M; rcases mem_union.mp hw2M with h | h
      · exact h
      · exact (hnot13 w2 h ((H.mem_neighborFinset y0 w2).mp hyw2)).elim
    obtain ⟨_, ⟨x1, hx1, hw1x1⟩, _⟩ := mem_filter.mp hw1_12
    obtain ⟨_, ⟨x2, hx2, hw2x2⟩, _⟩ := mem_filter.mp hw2_12
    have hx1_eq : x1 = p1 := by
      have h : x1 ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx1, w1, hw1_12, hw1x1⟩, hx1⟩
      rw [hp1_eq, mem_singleton] at h; exact h
    have hx2_eq : x2 = p1 := by
      have h : x2 ∈ V12 ∩ P1 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_left _ hx2, w2, hw2_12, hw2x2⟩, hx2⟩
      rw [hp1_eq, mem_singleton] at h; exact h
    rcases hc4 p1 w1 y0 w2 (hx1_eq ▸ hw1x1).symm ((H.mem_neighborFinset y0 w1).mp hyw1).symm
        ((H.mem_neighborFinset y0 w2).mp hyw2) (hx2_eq ▸ hw2x2) with h | h
    · exact ((Finset.disjoint_left.mp d12) hp1_P1 (h ▸ hy0P2)).elim
    · exact h
  have hy0_S1_pos : 0 < (H.neighborFinset y0 ∩ S1).card := by
    have h3 := hdeg3 y0 hy0P2
    have hL2_eq : M ∪ S1 = L2 := hS1_eq ▸ Finset.union_sdiff_of_subset hM_sub
    have hun : H.neighborFinset y0 ∩ L2 = (H.neighborFinset y0 ∩ M) ∪ (H.neighborFinset y0 ∩ S1) := by
      rw [← Finset.inter_union_distrib_left, hL2_eq]
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint
      ((hS1_eq ▸ Finset.disjoint_sdiff).mono Finset.inter_subset_right Finset.inter_subset_right)] at hc
    omega
  obtain ⟨u0, hu0_in⟩ := Finset.card_pos.mp hy0_S1_pos
  obtain ⟨hy0u0_m, hu0S1⟩ := mem_inter.mp hu0_in
  have hu0_L2 : u0 ∈ L2 := (mem_sdiff.mp (hS1_eq ▸ hu0S1)).1
  have hu0_degL3_ge2 : 2 ≤ (H.neighborFinset u0 ∩ L3).card := by
    have hle1 := hdeg_le1_P2 u0 hu0_L2 y0 hy0P2 ((H.mem_neighborFinset y0 u0).mp hy0u0_m).symm
    have htot := hL2_nbrs_split u0 hu0_L2
    have hd1 := hS1_deg1 u0 hu0S1; omega
  have hES_ge11 : 11 ≤ ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card := by
    rw [← Finset.add_sum_erase _ _ hu0S1]
    have hrest : (S1.erase u0).card ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := by
      calc (S1.erase u0).card = ∑ _u ∈ S1.erase u0, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
          have huS := mem_of_mem_erase hu
          have huL2 := (mem_sdiff.mp (hS1_eq ▸ huS)).1
          have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u huS
          have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
    rw [card_erase_of_mem hu0S1, hS1_c10] at hrest; omega
  let L3_M : Finset W := L3.filter (fun t => ∃ w ∈ M, H.Adj t w)
  let L3_S : Finset W := L3 \ L3_M
  have hL3_part : L3_M.card + L3_S.card = L3.card := by
    simpa [L3_S, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t => ∃ w ∈ M, H.Adj t w) L3)
  have hL3M_eq : L3_M.card = ∑ w ∈ M, (H.neighborFinset w ∩ L3).card := by
    rw [double_count_adj H M L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ M).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h1 : ∀ t ∈ L3_M, (H.neighborFinset t ∩ M).card = 1 := by
      intro t ht
      obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ htL3) w hwM htw
      have hsub : H.neighborFinset t ∩ M ⊆ H.neighborFinset t ∩ L2 := Finset.inter_subset_inter_left hM_sub
      have hge1 := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hwM⟩⟩
      have := Finset.card_le_card hsub; omega
    have h0 : ∀ t ∈ L3_S, (H.neighborFinset t ∩ M).card = 0 := by
      intro t ht; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, w, (mem_inter.mp hw).2,
        (H.mem_neighborFinset t w).mp (mem_inter.mp hw).1⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
  have hES_le : ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card ≤ 2 * L3_S.card := by
    rw [double_count_adj H S1 L3]
    have hdisj : Disjoint L3_M L3_S := Finset.disjoint_sdiff
    have hunion : L3_M ∪ L3_S = L3 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsp := Finset.sum_union (f := fun t => (H.neighborFinset t ∩ S1).card) hdisj
    rw [hunion] at hsp; rw [hsp]
    have h0 : ∀ t ∈ L3_M, (H.neighborFinset t ∩ S1).card = 0 := by
      intro t ht
      obtain ⟨htL3, w, hwM, htw⟩ := mem_filter.mp ht
      have hle1 := hmrule_L2 t (mem_union_right _ htL3) w hwM htw
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨htu_m, huS⟩ := mem_inter.mp hu
      have huw : u ≠ w := fun h => (mem_sdiff.mp (hS1_eq ▸ huS)).2 (h ▸ hwM)
      have hpair_sub : ({w, u} : Finset W) ⊆ H.neighborFinset t ∩ L2 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t w).mpr htw, hM_sub hwM⟩
        · rw [hv]; exact mem_inter.mpr ⟨htu_m, (mem_sdiff.mp (hS1_eq ▸ huS)).1⟩
      have := Finset.card_le_card hpair_sub; rw [card_pair huw.symm] at this; omega
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add]
    calc ∑ t ∈ L3_S, (H.neighborFinset t ∩ S1).card
        ≤ ∑ _t ∈ L3_S, 2 := Finset.sum_le_sum fun t ht =>
          (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
            (hdeg_L2_le2 t (mem_union_right _ (mem_sdiff.mp ht).1))
      _ = 2 * L3_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega
private lemma iso_case_thirty_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    {a b c : W} {L0 A B C L1 L2 L3 M M2 M3 S1 M_AB M_AC M_BC V_AB V_AC V_BC : Finset W}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (ha0 : a ∈ L0) (hb0 : b ∈ L0) (hc0 : c ∈ L0)
    (h01 : Disjoint L0 L1) (h012 : Disjoint (L0 ∪ L1) L2)
    (hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAsub : A ⊆ L1) (hBsub : B ⊆ L1) (hCsub : C ⊆ L1)
    (hL1_eq : L1 = A ∪ B ∪ C)
    (hA_adj : ∀ x ∈ A, H.Adj a x) (hB_adj : ∀ x ∈ B, H.Adj b x) (hC_adj : ∀ x ∈ C, H.Adj c x)
    (hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3)
    (hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3)
    (hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 3)
    (hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p)
    (hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4)
    (hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3)
    (hM_eq : M = L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card))
    (hM2_eq : M2 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2))
    (hM3_eq : M3 = L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3))
    (hS1_eq : S1 = L2 \ M)
    (hM_eq_M23 : M = M2 ∪ M3) (hM_card_eq : M.card = M2.card + M3.card)
    (hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card)
    (h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0)
    (hMAB_eq : M_AB = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)))
    (hMAC_eq : M_AC = M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)))
    (hMBC_eq : M_BC = M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)))
    (hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card)
    (hV_sum_le6 : V_AB.card + V_AC.card + V_BC.card ≤ 6)
    (hAB_b : M_AB.card ≤ 2 ∧ (M_AB.Nonempty → M_AB.card + 1 ≤ V_AB.card))
    (hAC_b : M_AC.card ≤ 2 ∧ (M_AC.Nonempty → M_AC.card + 1 ≤ V_AC.card))
    (hBC_b : M_BC.card ≤ 2 ∧ (M_BC.Nonempty → M_BC.card + 1 ≤ V_BC.card))
    (hdeg_L2_le2 : ∀ u ∈ L2 ∪ L3, (H.neighborFinset u ∩ L2).card ≤ 2)
    (hmrule_L2 : ∀ u ∈ L2 ∪ L3, ∀ w ∈ M, H.Adj u w → (H.neighborFinset u ∩ L2).card ≤ 1) :
    33 ≤ Fintype.card W := by
  classical
  have hM_sub : M ⊆ L2 := hM_eq ▸ Finset.filter_subset _ _
  have hS1_deg1 : ∀ u ∈ S1, (H.neighborFinset u ∩ L1).card = 1 := by
    intro u hu
    have huL2 := (mem_sdiff.mp (hS1_eq ▸ hu)).1
    have hu_notM := (mem_sdiff.mp (hS1_eq ▸ hu)).2
    have hb := hL2_degL1_bounds u huL2
    have hlt : ¬ (2 ≤ (H.neighborFinset u ∩ L1).card) := fun h => hu_notM (hM_eq ▸ mem_filter.mpr ⟨huL2, h⟩)
    omega
  have he1_eq : ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card = 18 := by
    rw [hL1_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
    rw [Finset.sum_congr rfl hdeg_A_L2, Finset.sum_congr rfl hdeg_B_L2, Finset.sum_congr rfl hdeg_C_L2]
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hAc, hBc, hCc]
  by_cases hM3_ne : M3.Nonempty
  · obtain ⟨w0, hw0⟩ := hM3_ne
    have hM_eq_w0 : M = {w0} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw => h3port_iso w0 hw0 w hw, fun h => h ▸ (by rw [hM_eq_M23]; exact mem_union_right _ hw0)⟩
    have hM3_card : M3.card = 1 := by
      have hle := Finset.card_le_card (show M3 ⊆ M by rw [hM_eq_M23]; exact Finset.subset_union_right)
      rw [hM_eq_w0, card_singleton] at hle
      have hge := Finset.card_pos.mpr ⟨w0, hw0⟩; omega
    have hM2_card : M2.card = 0 := by
      have : M.card = 1 := by rw [hM_eq_w0, card_singleton]
      omega
    have hL2_card : L2.card = 16 := by omega
    have hS1_card : S1.card = 15 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub
      rw [← hS1_eq, hM_eq_w0, card_singleton] at this; omega
    have hw0_L2 : w0 ∈ L2 := (mem_filter.mp (hM3_eq ▸ hw0)).1
    have hL3_ge8 : 8 ≤ L3.card := by
      let E_S : ℕ := ∑ u ∈ S1, (H.neighborFinset u ∩ L3).card
      by_cases hw0_to_L3 : (H.neighborFinset w0 ∩ L3).card = 1
      · obtain ⟨t0, ht0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ L3).card)
        obtain ⟨hw0t0_m, ht0L3⟩ := mem_inter.mp ht0_in
        have hw0t0 : H.Adj w0 t0 := (H.mem_neighborFinset w0 t0).mp hw0t0_m
        have ht0_no_S1 : (H.neighborFinset t0 ∩ S1).card = 0 := by
          have hle1 := hmrule_L2 t0 (mem_union_right _ ht0L3) w0 (by rw [hM_eq_w0]; simp) hw0t0.symm
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          obtain ⟨ht0u_m, huS⟩ := mem_inter.mp hu
          have huw0 : u ≠ w0 := fun h => (mem_sdiff.mp (hS1_eq ▸ huS)).2 (by rw [h, hM_eq_w0]; simp)
          have hpair_sub : ({w0, u} : Finset W) ⊆ H.neighborFinset t0 ∩ L2 := by
            intro v hv; simp only [mem_insert, mem_singleton] at hv
            rcases hv with hv | hv
            · rw [hv]; exact mem_inter.mpr ⟨(H.mem_neighborFinset t0 w0).mpr hw0t0.symm, hw0_L2⟩
            · rw [hv]; exact mem_inter.mpr ⟨ht0u_m, (mem_sdiff.mp (hS1_eq ▸ huS)).1⟩
          have := Finset.card_le_card hpair_sub; rw [card_pair huw0.symm] at this; omega
        have hES_ge15 : 15 ≤ E_S := by
          calc 15 = ∑ _u ∈ S1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS1_card]
            _ ≤ E_S := Finset.sum_le_sum fun u hu => by
              have huL2 := (mem_sdiff.mp (hS1_eq ▸ hu)).1
              have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u hu
              have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
        have hES_le : E_S ≤ 2 * (L3.erase t0).card := by
          dsimp only [E_S]
          rw [double_count_adj H S1 L3, ← Finset.add_sum_erase _ _ ht0L3, ht0_no_S1, zero_add]
          calc ∑ t ∈ L3.erase t0, (H.neighborFinset t ∩ S1).card
              ≤ ∑ _t ∈ L3.erase t0, 2 := Finset.sum_le_sum fun t ht =>
                (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
                  (hdeg_L2_le2 t (mem_union_right _ (mem_of_mem_erase ht)))
            _ = 2 * (L3.erase t0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [card_erase_of_mem ht0L3] at hES_le; omega
      · have hw0_L2_1 : (H.neighborFinset w0 ∩ L2).card = 1 := by
          have htot := hL2_nbrs_split w0 hw0_L2; have h3 := (mem_filter.mp (hM3_eq ▸ hw0)).2; omega
        obtain ⟨u0, hu0_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ L2).card)
        obtain ⟨hw0u0_m, hu0L2⟩ := mem_inter.mp hu0_in
        have hw0u0 : H.Adj w0 u0 := (H.mem_neighborFinset w0 u0).mp hw0u0_m
        have hu0_S1 : u0 ∈ S1 :=
          hS1_eq ▸ mem_sdiff.mpr ⟨hu0L2, by rw [hM_eq_w0, mem_singleton]; exact (H.ne_of_adj hw0u0).symm⟩
        have hu0_degL3 : (H.neighborFinset u0 ∩ L3).card = 2 := by
          have hle1 := hmrule_L2 u0 (mem_union_left _ hu0L2) w0 (by rw [hM_eq_w0]; simp) hw0u0.symm
          have hge1 := Finset.card_pos.mpr ⟨w0, mem_inter.mpr ⟨(H.mem_neighborFinset u0 w0).mpr hw0u0.symm, hw0_L2⟩⟩
          have htot := hL2_nbrs_split u0 hu0L2; have hd1 := hS1_deg1 u0 hu0_S1; omega
        have hES_ge16 : 16 ≤ E_S := by
          dsimp only [E_S]; rw [← Finset.add_sum_erase _ _ hu0_S1, hu0_degL3]
          have hrest : (S1.erase u0).card ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := by
            calc (S1.erase u0).card = ∑ _u ∈ S1.erase u0, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ u ∈ S1.erase u0, (H.neighborFinset u ∩ L3).card := Finset.sum_le_sum fun u hu => by
                have huS := mem_of_mem_erase hu; have huL2 := (mem_sdiff.mp (hS1_eq ▸ huS)).1
                have htot := hL2_nbrs_split u huL2; have hd1 := hS1_deg1 u huS
                have h2 := hdeg_L2_le2 u (mem_union_left _ huL2); omega
          rw [card_erase_of_mem hu0_S1, hS1_card] at hrest; omega
        have hES_le : E_S ≤ 2 * L3.card := by
          dsimp only [E_S]; rw [double_count_adj H S1 L3]
          calc ∑ t ∈ L3, (H.neighborFinset t ∩ S1).card
              ≤ ∑ _t ∈ L3, 2 := Finset.sum_le_sum fun t ht =>
                (Finset.card_le_card (Finset.inter_subset_inter_left (hS1_eq ▸ Finset.sdiff_subset))).trans
                  (hdeg_L2_le2 t (mem_union_right _ ht))
            _ = 2 * L3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
    have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
    rw [hS0123_card] at hle_univ; omega
  · have hM3_card : M3.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hM3_ne)
    have hM_eq_M2 : M = M2 := by
      rw [hM_eq_M23, Finset.not_nonempty_iff_eq_empty.mp hM3_ne, Finset.union_empty]
    have hL2_eq : M ∪ S1 = L2 := hS1_eq ▸ Finset.union_sdiff_of_subset hM_sub
    have hL2_card : L2.card + M2.card = 18 := by omega
    have hS1_card : S1.card + 2 * M2.card = 18 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub
      rw [← hS1_eq, hM_eq_M2] at this; omega
    have hL3_ge9 : 9 ≤ L3.card := by
      have hmb : 2 * M.card + S1.card ≤ 2 * L3.card := by
        refine master_multiport_bound H M S1 L3 (hS1_eq ▸ Finset.disjoint_sdiff) ?_ ?_ ?_ ?_
        · intro w hw; rw [hL2_eq]
          have htot := hL2_nbrs_split w (hM_sub hw)
          have hd2 := (mem_filter.mp (hM2_eq ▸ (hM_eq_M2 ▸ hw))).2; omega
        · intro u hu; rw [hL2_eq]
          have htot := hL2_nbrs_split u (mem_sdiff.mp (hS1_eq ▸ hu)).1
          have hd1 := hS1_deg1 u hu; omega
        · intro u hu; rw [hL2_eq] at hu ⊢; exact hdeg_L2_le2 u hu
        · intro u hu w hw huw; rw [hL2_eq] at hu ⊢; exact hmrule_L2 u hu w hw huw
      rw [hM_eq_M2] at hmb; omega
    have h1 : M_AB.card = 0 ∨ M_AB.card + 1 ≤ V_AB.card := by
      by_cases h : M_AB.Nonempty; · exact Or.inr (hAB_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have h2 : M_AC.card = 0 ∨ M_AC.card + 1 ≤ V_AC.card := by
      by_cases h : M_AC.Nonempty; · exact Or.inr (hAC_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have h3 : M_BC.card = 0 ∨ M_BC.card + 1 ≤ V_BC.card := by
      by_cases h : M_BC.Nonempty; · exact Or.inr (hBC_b.2 h)
      · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    have b1 := hAB_b.1; have b2 := hAC_b.1; have b3 := hBC_b.1
    by_cases hM2_le3 : M2.card ≤ 3
    · have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
    · have hM2_eq4 : M2.card = 4 := by omega
      have hM_c4 : M.card = 4 := by rw [hM_eq_M2, hM2_eq4]
      have hS1_c10 : S1.card = 10 := by omega
      have hM_deg2 : ∀ w ∈ M, (H.neighborFinset w ∩ L1).card = 2 := by
        intro w hw
        have hw2 : w ∈ M2 := hM_eq_M2 ▸ hw
        rw [hM2_eq] at hw2
        exact (mem_filter.mp hw2).2
      have h2_cases : (M_AB.card = 2 ∧ M_AC.card = 2) ∨
          (M_AB.card = 2 ∧ M_BC.card = 2) ∨ (M_AC.card = 2 ∧ M_BC.card = 2) := by omega
      have hL3_ge10 : 10 ≤ L3.card := by
        rcases h2_cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 a b c A B C ha0 hb0 hc0 hab_ne hbc_ne hca_ne
            hab hbc hca hAsub hBsub hCsub hAB hAC hBC hAc hBc hCc hA_adj hB_adj hC_adj hdeg_B_L2 hL1_eq.symm
            (by rw [hM_eq_M2, ← hMAB_eq]; exact c1) (by rw [hM_eq_M2, ← hMAC_eq]; exact c2)
        · have hM_BA : (M.filter (fun w => (∃ x ∈ B, H.Adj w x) ∧ (∃ y ∈ A, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c1, hMAB_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hB, hA⟩ => ⟨h, hA, hB⟩, fun ⟨h, hA, hB⟩ => ⟨h, hB, hA⟩⟩
          have hL1_un : B ∪ A ∪ C = L1 := by rw [hL1_eq, Finset.union_comm B A]
          exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 b a c B A C hb0 ha0 hc0 hab_ne.symm hca_ne.symm hbc_ne.symm
            hab.symm hca.symm hbc.symm hBsub hAsub hCsub hAB.symm hBC hAC hBc hAc hCc hB_adj hA_adj hC_adj
            hdeg_A_L2 hL1_un hM_BA (by rw [hM_eq_M2, ← hMBC_eq]; exact c2)
        · have hM_CA : (M.filter (fun w => (∃ x ∈ C, H.Adj w x) ∧ (∃ y ∈ A, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c1, hMAC_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hC, hA⟩ => ⟨h, hA, hC⟩, fun ⟨h, hA, hC⟩ => ⟨h, hC, hA⟩⟩
          have hM_CB : (M.filter (fun w => (∃ x ∈ C, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y))).card = 2 := by
            rw [hM_eq_M2, ← c2, hMBC_eq]; congr 1; ext w; simp only [mem_filter]
            exact ⟨fun ⟨h, hC, hB⟩ => ⟨h, hB, hC⟩, fun ⟨h, hB, hC⟩ => ⟨h, hC, hB⟩⟩
          have hL1_un : C ∪ A ∪ B = L1 := by rw [hL1_eq, Finset.union_assoc, Finset.union_comm C (A ∪ B)]
          exact iso_star_boost_ge10 H hc4 hno8 h01 h012 hM_sub hS1_eq hM_c4 hS1_c10 hM_deg2 hS1_deg1
            hL2_par hL2_nbrs_split hdeg_L2_le2 hmrule_L2 c a b C A B hc0 ha0 hb0 hca_ne hab_ne hbc_ne
            hca hab hbc hCsub hAsub hBsub hAC.symm hBC.symm hAB hCc hAc hBc hC_adj hA_adj hB_adj
            hdeg_A_L2 hL1_un hM_CA hM_CB
      have hle_univ := Finset.card_le_univ (L0 ∪ L1 ∪ L2 ∪ L3)
      rw [hS0123_card] at hle_univ; omega
theorem thirty_three_of_leaf_or_isolated_triangle
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h4 : ∀ v : W, H.degree v = 4)
    (hc4 : ∀ a x b y : W, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ SimpleGraph.cycleGraph 8 ⊑ H)
    (a b c : W) (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hiso_a : ∀ u v : W, H.Adj a u → H.Adj a v → H.Adj u v → ({u, v} : Finset W) = {b, c})
    (hiso_b : ∀ u v : W, H.Adj b u → H.Adj b v → H.Adj u v → ({u, v} : Finset W) = {a, c}) :
    33 ≤ Fintype.card W := by
  classical
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hca_ne : c ≠ a := H.ne_of_adj hca
  let L0 : Finset W := {a, b, c}
  let A : Finset W := ((H.neighborFinset a).erase b).erase c
  let B : Finset W := ((H.neighborFinset b).erase a).erase c
  let C : Finset W := ((H.neighborFinset c).erase a).erase b
  have ha0 : a ∈ L0 := by simp [L0]
  have hb0 : b ∈ L0 := by simp [L0]
  have hc0 : c ∈ L0 := by simp [L0]
  have hL0_card : L0.card = 3 := by
    rw [card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]), card_pair hbc_ne]
  have hA_card : A.card = 2 := by
    have hbN : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
    have hcN : c ∈ (H.neighborFinset a).erase b :=
      mem_erase.mpr ⟨hbc_ne.symm, (H.mem_neighborFinset a c).mpr hca.symm⟩
    rw [card_erase_of_mem hcN, card_erase_of_mem hbN, card_neighborFinset_eq_degree, h4 a]
  have hB_card : B.card = 2 := by
    have haN : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hab.symm
    have hcN : c ∈ (H.neighborFinset b).erase a :=
      mem_erase.mpr ⟨hca_ne, (H.mem_neighborFinset b c).mpr hbc⟩
    rw [card_erase_of_mem hcN, card_erase_of_mem haN, card_neighborFinset_eq_degree, h4 b]
  have hC_card : C.card = 2 := by
    have haN : a ∈ H.neighborFinset c := (H.mem_neighborFinset c a).mpr hca
    have hbN : b ∈ (H.neighborFinset c).erase a :=
      mem_erase.mpr ⟨hab_ne.symm, (H.mem_neighborFinset c b).mpr hbc.symm⟩
    rw [card_erase_of_mem hbN, card_erase_of_mem haN, card_neighborFinset_eq_degree, h4 c]
  have hA_adj : ∀ x ∈ A, H.Adj a x := fun x hx =>
    (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hB_adj : ∀ x ∈ B, H.Adj b x := fun x hx =>
    (H.mem_neighborFinset b x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hC_adj : ∀ x ∈ C, H.Adj c x := fun x hx =>
    (H.mem_neighborFinset c x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
  have hA_notL0 : Disjoint L0 A := by
    rw [Finset.disjoint_left]; intro x hxL0 hxA
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxA)
    have hxc : x ≠ c := (mem_erase.mp hxA).1
    have hxb : x ≠ b := (mem_erase.mp (mem_of_mem_erase hxA)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
    · exact hxb rfl
    · exact hxc rfl
  have hB_notL0 : Disjoint L0 B := by
    rw [Finset.disjoint_left]; intro x hxL0 hxB
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxB)
    have hxc : x ≠ c := (mem_erase.mp hxB).1
    have hxa : x ≠ a := (mem_erase.mp (mem_of_mem_erase hxB)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact hxa rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
    · exact hxc rfl
  have hC_notL0 : Disjoint L0 C := by
    rw [Finset.disjoint_left]; intro x hxL0 hxC
    have hx_nb := mem_of_mem_erase (mem_of_mem_erase hxC)
    have hxb : x ≠ b := (mem_erase.mp hxC).1
    have hxa : x ≠ a := (mem_erase.mp (mem_of_mem_erase hxC)).1
    simp only [L0, mem_insert, mem_singleton] at hxL0
    rcases hxL0 with rfl | rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
    · exact H.loopless.irrefl x ((H.mem_neighborFinset x x).mp hx_nb)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases hc4 a x b c (hA_adj x hxA) (hB_adj x hxB).symm hbc hca with h | h
    · exact hab_ne h
    · exact (mem_erase.mp hxA).1 h
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    rcases hc4 a x c b (hA_adj x hxA) (hC_adj x hxC).symm hbc.symm hab.symm with h | h
    · exact hca_ne.symm h
    · exact (mem_erase.mp (mem_of_mem_erase hxA)).1 h
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    rcases hc4 b x c a (hB_adj x hxB) (hC_adj x hxC).symm hca hab with h | h
    · exact hbc_ne h
    · exact (mem_erase.mp (mem_of_mem_erase hxB)).1 h
  obtain ⟨c1, c2, hc12_ne, hC_eq⟩ := Finset.card_eq_two.mp hC_card
  let L1 : Finset W := A ∪ B ∪ C
  have hL1_card : L1.card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
    rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card, hC_card]
  have h01 : Disjoint L0 L1 :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hA_notL0, hB_notL0⟩, hC_notL0⟩
  have hAsub : A ⊆ L1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBsub : B ⊆ L1 := Finset.subset_union_right.trans Finset.subset_union_left
  have hCsub : C ⊆ L1 := Finset.subset_union_right
  have hno_A_bc : ∀ x ∈ A, ¬ H.Adj x b ∧ ¬ H.Adj x c := by
    intro x hx; constructor
    · intro hxb; exact (Finset.disjoint_left.mp hAB) hx (mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hA_adj x hx)).symm, (H.mem_neighborFinset b x).mpr hxb.symm⟩⟩)
    · intro hxc; exact (Finset.disjoint_left.mp hAC) hx (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hA_adj x hx)).symm, (H.mem_neighborFinset c x).mpr hxc.symm⟩⟩)
  have hno_B_ac : ∀ x ∈ B, ¬ H.Adj x a ∧ ¬ H.Adj x c := by
    intro x hx; constructor
    · intro hxa; exact (Finset.disjoint_left.mp hAB) (mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_erase.mpr ⟨(H.ne_of_adj (hB_adj x hx)).symm, (H.mem_neighborFinset a x).mpr hxa.symm⟩⟩) hx
    · intro hxc; exact (Finset.disjoint_left.mp hBC) hx (mem_erase.mpr ⟨(H.ne_of_adj (hB_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (H.mem_neighborFinset c x).mpr hxc.symm⟩⟩)
  have hno_C_ab : ∀ x ∈ C, ¬ H.Adj x a ∧ ¬ H.Adj x b := by
    intro x hx; constructor
    · intro hxa; exact (Finset.disjoint_left.mp hAC) (mem_erase.mpr ⟨(H.ne_of_adj (hC_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp hx).1, (H.mem_neighborFinset a x).mpr hxa.symm⟩⟩) hx
    · intro hxb; exact (Finset.disjoint_left.mp hBC) (mem_erase.mpr ⟨(H.ne_of_adj (hC_adj x hx)).symm,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (H.mem_neighborFinset b x).mpr hxb.symm⟩⟩) hx
  have hno_AB_edge : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y := by
    intro x hx y hy hxy
    rcases hc4 a x y b (hA_adj x hx) hxy (hB_adj y hy).symm hab.symm with h | h
    · exact (Finset.disjoint_left.mp hB_notL0) ha0 (h ▸ hy)
    · exact (Finset.disjoint_left.mp hA_notL0) hb0 (h.symm ▸ hx)
  have hno_AC_edge : ∀ x ∈ A, ∀ z ∈ C, ¬ H.Adj x z := by
    intro x hx z hz hxz
    rcases hc4 a x z c (hA_adj x hx) hxz (hC_adj z hz).symm hca with h | h
    · exact (Finset.disjoint_left.mp hC_notL0) ha0 (h ▸ hz)
    · exact (Finset.disjoint_left.mp hA_notL0) hc0 (h.symm ▸ hx)
  have hno_BC_edge : ∀ y ∈ B, ∀ z ∈ C, ¬ H.Adj y z := by
    intro y hy z hz hyz
    rcases hc4 b y z c (hB_adj y hy) hyz (hC_adj z hz).symm hbc.symm with h | h
    · exact (Finset.disjoint_left.mp hC_notL0) hb0 (h ▸ hz)
    · exact (Finset.disjoint_left.mp hB_notL0) hc0 (h.symm ▸ hy)
  have hno_AA_edge : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hpair := hiso_a x y (hA_adj x hx) (hA_adj y hy) hxy
    have hx_in : x ∈ ({b, c} : Finset W) := by rw [← hpair]; simp
    have hxL0 : x ∈ L0 := by simp only [mem_insert, mem_singleton] at hx_in; rcases hx_in with rfl | rfl <;> assumption
    exact (Finset.disjoint_left.mp hA_notL0) hxL0 hx
  have hno_BB_edge : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hpair := hiso_b x y (hB_adj x hx) (hB_adj y hy) hxy
    have hx_in : x ∈ ({a, c} : Finset W) := by rw [← hpair]; simp
    have hxL0 : x ∈ L0 := by simp only [mem_insert, mem_singleton] at hx_in; rcases hx_in with rfl | rfl <;> assumption
    exact (Finset.disjoint_left.mp hB_notL0) hxL0 hx
  let L2 : Finset W := (Finset.univ \ (L0 ∪ L1)).filter (fun w => ∃ u ∈ L1, H.Adj w u)
  let L3 : Finset W := (Finset.univ \ (L0 ∪ L1 ∪ L2)).filter (fun t => ∃ w ∈ L2, H.Adj t w)
  have h012 : Disjoint (L0 ∪ L1) L2 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have h0123 : Disjoint (L0 ∪ L1 ∪ L2) L3 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
  have hS0123_card : (L0 ∪ L1 ∪ L2 ∪ L3).card = 9 + L2.card + L3.card := by
    rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
      Finset.card_union_of_disjoint h01, hL0_card, hL1_card]
  have hN_L0_sub : ∀ v ∈ L0, H.neighborFinset v ⊆ L0 ∪ L1 := by
    intro v hv w hw
    simp only [L0, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · by_cases hwb : w = b
      · exact mem_union_left _ (hwb ▸ hb0)
      · by_cases hwc : w = c
        · exact mem_union_left _ (hwc ▸ hc0)
        · exact mem_union_right _ (hAsub (mem_erase.mpr ⟨hwc, mem_erase.mpr ⟨hwb, hw⟩⟩))
    · by_cases hwa : w = a
      · exact mem_union_left _ (hwa ▸ ha0)
      · by_cases hwc : w = c
        · exact mem_union_left _ (hwc ▸ hc0)
        · exact mem_union_right _ (hBsub (mem_erase.mpr ⟨hwc, mem_erase.mpr ⟨hwa, hw⟩⟩))
    · by_cases hwa : w = a
      · exact mem_union_left _ (hwa ▸ ha0)
      · by_cases hwb : w = b
        · exact mem_union_left _ (hwb ▸ hb0)
        · exact mem_union_right _ (hCsub (mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hw⟩⟩))
  have hL2_nbrs_split : ∀ w ∈ L2,
      (H.neighborFinset w ∩ L1).card + (H.neighborFinset w ∩ L2).card +
        (H.neighborFinset w ∩ L3).card = 4 := by
    intro w hw
    have hsub : H.neighborFinset w ⊆ L1 ∪ L2 ∪ L3 := by
      intro z hz
      have hwz := (H.mem_neighborFinset w z).mp hz
      by_cases hzS01 : z ∈ L0 ∪ L1
      · rcases mem_union.mp hzS01 with hzL0 | hzL1
        · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (hN_L0_sub z hzL0 ((H.mem_neighborFinset z w).mpr hwz.symm))).elim
        · exact mem_union_left _ (mem_union_left _ hzL1)
      · by_cases hzL2 : z ∈ L2
        · exact mem_union_left _ (mem_union_right _ hzL2)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, w, hw, hwz.symm⟩)
          intro hzS012; rcases mem_union.mp hzS012 with h1 | h2; exact hzS01 h1; exact hzL2 h2
    have h12 : Disjoint L1 L2 := h012.mono_left Finset.subset_union_right
    have h123 : Disjoint (L1 ∪ L2) L3 :=
      h0123.mono_left (Finset.union_subset_union_left Finset.subset_union_right)
    have heq : H.neighborFinset w =
        (H.neighborFinset w ∩ L1) ∪ (H.neighborFinset w ∩ L2) ∪ (H.neighborFinset w ∩ L3) := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr hsub]
    have hcard := congrArg Finset.card heq
    rw [card_neighborFinset_eq_degree, h4 w] at hcard
    rw [Finset.card_union_of_disjoint (h123.mono
      (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right)] at hcard
    rw [Finset.card_union_of_disjoint (h12.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard
    exact hcard.symm
  have hdeg_A_L2 : ∀ x ∈ A, (H.neighborFinset x ∩ L2).card = 3 := by
    intro x hx
    have hsub : H.neighborFinset x ∩ (L0 ∪ L1) = {a} := by
      ext z; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hxz, hzS⟩
        rcases mem_union.mp hzS with hzL0 | hzL1
        · simp only [L0, mem_insert, mem_singleton] at hzL0
          rcases hzL0 with rfl | rfl | rfl
          · rfl
          · exact ((hno_A_bc x hx).1 hxz).elim
          · exact ((hno_A_bc x hx).2 hxz).elim
        · rcases mem_union.mp hzL1 with hzAB | hzC
          · rcases mem_union.mp hzAB with hzA | hzB
            · exact (hno_AA_edge x hx z hzA hxz).elim
            · exact (hno_AB_edge x hx z hzB hxz).elim
          · exact (hno_AC_edge x hx z hzC hxz).elim
      · rintro rfl; exact ⟨(hA_adj x hx).symm, mem_union_left _ ha0⟩
    have hL2_eq : H.neighborFinset x ∩ L2 = H.neighborFinset x \ (L0 ∪ L1) := by
      ext z; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
      exact ⟨fun ⟨hxz, hzS, _⟩ => ⟨hxz, hzS⟩, fun ⟨hxz, hzS⟩ => ⟨hxz, hzS, x, hAsub hx, hxz.symm⟩⟩
    rw [hL2_eq]
    have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset x) (L0 ∪ L1)
    rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 x] at hadd; omega
  have hdeg_B_L2 : ∀ y ∈ B, (H.neighborFinset y ∩ L2).card = 3 := by
    intro y hy
    have hsub : H.neighborFinset y ∩ (L0 ∪ L1) = {b} := by
      ext z; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hyz, hzS⟩
        rcases mem_union.mp hzS with hzL0 | hzL1
        · simp only [L0, mem_insert, mem_singleton] at hzL0
          rcases hzL0 with rfl | rfl | rfl
          · exact ((hno_B_ac y hy).1 hyz).elim
          · rfl
          · exact ((hno_B_ac y hy).2 hyz).elim
        · rcases mem_union.mp hzL1 with hzAB | hzC
          · rcases mem_union.mp hzAB with hzA | hzB
            · exact (hno_AB_edge z hzA y hy hyz.symm).elim
            · exact (hno_BB_edge y hy z hzB hyz).elim
          · exact (hno_BC_edge y hy z hzC hyz).elim
      · rintro rfl; exact ⟨(hB_adj y hy).symm, mem_union_left _ hb0⟩
    have hL2_eq : H.neighborFinset y ∩ L2 = H.neighborFinset y \ (L0 ∪ L1) := by
      ext z; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
      exact ⟨fun ⟨hyz, hzS, _⟩ => ⟨hyz, hzS⟩, fun ⟨hyz, hzS⟩ => ⟨hyz, hzS, y, hBsub hy, hyz.symm⟩⟩
    rw [hL2_eq]
    have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset y) (L0 ∪ L1)
    rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 y] at hadd; omega
  have hle1_A : ∀ w ∈ L2, (H.neighborFinset w ∩ A).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxA⟩ := mem_inter.mp hx; obtain ⟨hwy, hyA⟩ := mem_inter.mp hy
    rcases hc4 x w y a ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hA_adj y hyA).symm (hA_adj x hxA) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ ha0))).elim
  have hle1_B : ∀ w ∈ L2, (H.neighborFinset w ∩ B).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxB⟩ := mem_inter.mp hx; obtain ⟨hwy, hyB⟩ := mem_inter.mp hy
    rcases hc4 x w y b ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hB_adj y hyB).symm (hB_adj x hxB) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ hb0))).elim
  have hle1_C : ∀ w ∈ L2, (H.neighborFinset w ∩ C).card ≤ 1 := by
    intro w hw; refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hwx, hxC⟩ := mem_inter.mp hx; obtain ⟨hwy, hyC⟩ := mem_inter.mp hy
    rcases hc4 x w y c ((H.mem_neighborFinset w x).mp hwx).symm
        ((H.mem_neighborFinset w y).mp hwy) (hC_adj y hyC).symm (hC_adj x hxC) with h | h
    · exact h
    · exact ((mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_union_left _ (h ▸ hc0))).elim
  have hL1_deg_split : ∀ w : W,
      (H.neighborFinset w ∩ L1).card =
        (H.neighborFinset w ∩ A).card + (H.neighborFinset w ∩ B).card + (H.neighborFinset w ∩ C).card := by
    intro w
    have h1 : H.neighborFinset w ∩ L1 =
        (H.neighborFinset w ∩ A) ∪ (H.neighborFinset w ∩ B) ∪ (H.neighborFinset w ∩ C) := by
      dsimp only [L1]; rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    rw [h1, Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩).mono
      (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right)]
    rw [Finset.card_union_of_disjoint (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hL2_degL1_bounds : ∀ w ∈ L2, 1 ≤ (H.neighborFinset w ∩ L1).card ∧ (H.neighborFinset w ∩ L1).card ≤ 3 := by
    intro w hw
    obtain ⟨_, u, huL1, hwu⟩ := mem_filter.mp hw
    have hge1 := Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset w u).mpr hwu, huL1⟩⟩
    have hle3 : (H.neighborFinset w ∩ L1).card ≤ 3 := by
      rw [hL1_deg_split w]; have := hle1_A w hw; have := hle1_B w hw; have := hle1_C w hw; omega
    exact ⟨hge1, hle3⟩
  let M : Finset W := L2.filter (fun w => 2 ≤ (H.neighborFinset w ∩ L1).card)
  let M3 : Finset W := L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 3)
  let M2 : Finset W := L2.filter (fun w => (H.neighborFinset w ∩ L1).card = 2)
  let S1 : Finset W := L2 \ M
  have hM_sub : M ⊆ L2 := Finset.filter_subset _ _
  have hM_eq_M23 : M = M2 ∪ M3 := by
    ext w; simp only [M, M2, M3, mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hge2⟩
      have hle3 := (hL2_degL1_bounds w hw).2
      rcases (by omega : (H.neighborFinset w ∩ L1).card = 2 ∨ (H.neighborFinset w ∩ L1).card = 3) with h2 | h3
      · exact Or.inl ⟨hw, h2⟩
      · exact Or.inr ⟨hw, h3⟩
    · rintro (⟨hw, h2⟩ | ⟨hw, h3⟩) <;> exact ⟨hw, by omega⟩
  have hM23_disj : Disjoint M2 M3 := by
    rw [Finset.disjoint_left]; intro w hw2 hw3
    have h2 := (mem_filter.mp hw2).2; have h3 := (mem_filter.mp hw3).2; omega
  have hM_card_eq : M.card = M2.card + M3.card := by
    rw [hM_eq_M23, Finset.card_union_of_disjoint hM23_disj]
  have hM_two : ∀ w ∈ M,
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y)) ∨
      ((∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z)) ∨
      ((∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)) := by
    intro w hw
    obtain ⟨hwL2, hge2⟩ := mem_filter.mp hw
    have hsp := hL1_deg_split w
    have hA1 := hle1_A w hwL2; have hB1 := hle1_B w hwL2; have hC1 := hle1_C w hwL2
    have hpos : ∀ X : Finset W, 1 ≤ (H.neighborFinset w ∩ X).card → ∃ x ∈ X, H.Adj w x := fun X hX => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ X).card)
      exact ⟨x, (mem_inter.mp hx).2, (H.mem_neighborFinset w x).mp (mem_inter.mp hx).1⟩
    by_cases ha_p : 1 ≤ (H.neighborFinset w ∩ A).card
    · by_cases hb_p : 1 ≤ (H.neighborFinset w ∩ B).card
      · exact Or.inl ⟨hpos A ha_p, hpos B hb_p⟩
      · exact Or.inr (Or.inl ⟨hpos A ha_p, hpos C (by omega)⟩)
    · exact Or.inr (Or.inr ⟨hpos B (by omega), hpos C (by omega)⟩)
  have hL2_par : ∀ w ∈ L2, ∃ p ∈ L1, H.Adj w p := fun w hw => (mem_filter.mp hw).2
  obtain ⟨hcross, hdeg_L2_le2, hmrule_L2⟩ := deg_L2_le2_and_mrule H hc4 hno8 hab_ne hbc_ne hca_ne
    hab hbc hca ha0 hb0 hc0 h01 h012 h0123 hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
    hA_adj hB_adj hC_adj hL2_par hM_sub hM_two
  have h3port_iso : ∀ w0 ∈ M3, ∀ w1 ∈ M, w1 = w0 := by
    intro w0 hw0 w1 hw1; by_contra hne
    have hw0L2 : w0 ∈ L2 := (mem_filter.mp hw0).1
    have hw1L2 : w1 ∈ L2 := hM_sub hw1
    have hw0_deg3 := (mem_filter.mp hw0).2
    have hsp0 := hL1_deg_split w0
    have hA0 := hle1_A w0 hw0L2; have hB0 := hle1_B w0 hw0L2; have hC0 := hle1_C w0 hw0L2
    obtain ⟨pa, hpa_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ A).card)
    obtain ⟨pb, hpb_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ B).card)
    obtain ⟨pc, hpc_in⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card)
    have hpaA := (mem_inter.mp hpa_in).2; have hpbB := (mem_inter.mp hpb_in).2; have hpcC := (mem_inter.mp hpc_in).2
    have hw0pa := (H.mem_neighborFinset w0 pa).mp (mem_inter.mp hpa_in).1
    have hw0pb := (H.mem_neighborFinset w0 pb).mp (mem_inter.mp hpb_in).1
    have hw0pc := (H.mem_neighborFinset w0 pc).mp (mem_inter.mp hpc_in).1
    rcases hM_two w1 hw1 with ⟨⟨qa, hqaA, hw1qa⟩, ⟨qb, hqbB, hw1qb⟩⟩ |
        ⟨⟨qa, hqaA, hw1qa⟩, ⟨qc, hqcC, hw1qc⟩⟩ | ⟨⟨qb, hqbB, hw1qb⟩, ⟨qc, hqcC, hw1qc⟩⟩
    · exact c8_three_port_kill hc4 hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hab hbc hca
        hAsub hBsub hCsub hAB hAC hBC hpaA hpbB hpcC hqaA hqbB (hA_adj pa hpaA) (hB_adj pb hpbB)
        (hC_adj pc hpcC) (hA_adj qa hqaA) (hB_adj qb hqbB) hw0L2 hw1L2 hne hw0pa hw0pb hw0pc hw1qa hw1qb
    · exact c8_three_port_kill hc4 hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm
        hca.symm hbc.symm hab.symm hAsub hCsub hBsub hAC hAB hBC.symm hpaA hpcC hpbB hqaA hqcC
        (hA_adj pa hpaA) (hC_adj pc hpcC) (hB_adj pb hpbB) (hA_adj qa hqaA) (hC_adj qc hqcC)
        hw0L2 hw1L2 hne hw0pa hw0pc hw0pb hw1qa hw1qc
    · exact c8_three_port_kill hc4 hno8 h01 h012 hb0 hc0 ha0 hbc_ne hca_ne hab_ne hbc hca hab
        hBsub hCsub hAsub hBC hAB.symm hAC.symm hpbB hpcC hpaA hqbB hqcC
        (hB_adj pb hpbB) (hC_adj pc hpcC) (hA_adj pa hpaA) (hB_adj qb hqbB) (hC_adj qc hqcC)
        hw0L2 hw1L2 hne hw0pb hw0pc hw0pa hw1qb hw1qc
  have hL2_card_formula : L2.card + 2 * M3.card + M2.card = ∑ u ∈ L1, (H.neighborFinset u ∩ L2).card := by
    rw [double_count_adj H L1 L2]
    have hpart : L2 = S1 ∪ M2 ∪ M3 := by
      have h1 : S1 ∪ M = L2 := Finset.sdiff_union_of_subset hM_sub
      rw [← h1, hM_eq_M23, Finset.union_assoc]
    have hS1M2 : Disjoint S1 M2 :=
      Finset.sdiff_disjoint.mono_right (by rw [hM_eq_M23]; exact Finset.subset_union_left)
    have hS1M2_M3 : Disjoint (S1 ∪ M2) M3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint.mono_right
        (by rw [hM_eq_M23]; exact Finset.subset_union_right), hM23_disj⟩
    have hS1_deg1 : ∀ w ∈ S1, (H.neighborFinset w ∩ L1).card = 1 := by
      intro w hw
      obtain ⟨hwL2, hnotM⟩ := mem_sdiff.mp hw
      have hb := hL2_degL1_bounds w hwL2
      have hlt : ¬ (2 ≤ (H.neighborFinset w ∩ L1).card) := fun h => hnotM (mem_filter.mpr ⟨hwL2, h⟩)
      omega
    have hcard_split : L2.card = S1.card + M2.card + M3.card := by
      rw [hpart, Finset.card_union_of_disjoint hS1M2_M3, Finset.card_union_of_disjoint hS1M2]
    have hS1_sum : ∑ w ∈ S1, (H.neighborFinset w ∩ L1).card = S1.card := by
      rw [Finset.sum_congr rfl hS1_deg1, Finset.sum_const, smul_eq_mul, mul_one]
    have hM2_sum : ∑ w ∈ M2, (H.neighborFinset w ∩ L1).card = 2 * M2.card := by
      rw [Finset.sum_congr rfl (fun w hw => (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hM3_sum : ∑ w ∈ M3, (H.neighborFinset w ∩ L1).card = 3 * M3.card := by
      rw [Finset.sum_congr rfl (fun w hw => (mem_filter.mp hw).2), Finset.sum_const, smul_eq_mul, mul_comm]
    calc L2.card + 2 * M3.card + M2.card
        = S1.card + 2 * M2.card + 3 * M3.card := by omega
      _ = ∑ w ∈ S1, (H.neighborFinset w ∩ L1).card + ∑ w ∈ M2, (H.neighborFinset w ∩ L1).card +
          ∑ w ∈ M3, (H.neighborFinset w ∩ L1).card := by rw [hS1_sum, hM2_sum, hM3_sum]
      _ = ∑ w ∈ L2, (H.neighborFinset w ∩ L1).card := by
          conv_rhs => rw [hpart]
          rw [Finset.sum_union hS1M2_M3, Finset.sum_union hS1M2]
  let M_AB : Finset W := M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y))
  let M_AC : Finset W := M2.filter (fun w => (∃ x ∈ A, H.Adj w x) ∧ (∃ z ∈ C, H.Adj w z))
  let M_BC : Finset W := M2.filter (fun w => (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z))
  let V_AB : Finset W := (A ∪ B).filter (fun u => ∃ w ∈ M_AB, H.Adj w u)
  let V_AC : Finset W := (A ∪ C).filter (fun u => ∃ w ∈ M_AC, H.Adj w u)
  let V_BC : Finset W := (B ∪ C).filter (fun u => ∃ w ∈ M_BC, H.Adj w u)
  have hM2_split : M2 = M_AB ∪ M_AC ∪ M_BC := by
    ext w; simp only [M_AB, M_AC, M_BC, mem_union, mem_filter]
    constructor
    · intro hw2
      rcases hM_two w (by rw [hM_eq_M23]; exact mem_union_left _ hw2) with h | h | h
      · exact Or.inl (Or.inl ⟨hw2, h⟩)
      · exact Or.inl (Or.inr ⟨hw2, h⟩)
      · exact Or.inr ⟨hw2, h⟩
    · rintro ((⟨hw2, _⟩ | ⟨hw2, _⟩) | ⟨hw2, _⟩) <;> exact hw2
  have hno_all3 : ∀ w ∈ M2, ¬ ((∃ x ∈ A, H.Adj w x) ∧ (∃ y ∈ B, H.Adj w y) ∧ (∃ z ∈ C, H.Adj w z)) := by
    rintro w hw2 ⟨⟨x, hxA, hwx⟩, ⟨y, hyB, hwy⟩, ⟨z, hzC, hwz⟩⟩
    have hd2 := (mem_filter.mp hw2).2; have hsp := hL1_deg_split w
    have pA := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset w x).mpr hwx, hxA⟩⟩
    have pB := Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy, hyB⟩⟩
    have pC := Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, hzC⟩⟩
    omega
  have hM2_disj_AB_AC : Disjoint M_AB M_AC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hM2_disj_AB_BC : Disjoint M_AB M_BC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hM2_disj_AC_BC : Disjoint M_AC M_BC := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hno_all3 w (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1, (mem_filter.mp h1).2.2⟩
  have hM2_card_sum : M2.card = M_AB.card + M_AC.card + M_BC.card := by
    conv_lhs => rw [hM2_split]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hM2_disj_AB_BC, hM2_disj_AC_BC⟩)]
    rw [Finset.card_union_of_disjoint hM2_disj_AB_AC]
  have hV_disj_AB_AC : Disjoint V_AB V_AC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAB, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huAC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AB_AC) hw1 (h ▸ hw2)
    have huA : u ∈ A := by
      rcases mem_union.mp huAB with h | h
      · exact h
      · rcases mem_union.mp huAC with hA | hC
        · exact hA
        · exact ((Finset.disjoint_left.mp hBC) h hC).elim
    obtain ⟨hw1M2, _, ⟨y, hyB, hw1y⟩⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, _, ⟨z, hzC, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 hb0 ha0 hc0 hab_ne.symm hca_ne.symm hbc_ne.symm hab.symm hca.symm
      hBsub hAsub hCsub hAB.symm hBC hAC hyB huA hzC (hB_adj y hyB) (hC_adj z hzC)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1y hw1u hw2u hw2z
  have hV_disj_AB_BC : Disjoint V_AB V_BC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAB, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huBC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AB_BC) hw1 (h ▸ hw2)
    have huB : u ∈ B := by
      rcases mem_union.mp huAB with hA | hB
      · rcases mem_union.mp huBC with hB | hC
        · exact hB
        · exact ((Finset.disjoint_left.mp hAC) hA hC).elim
      · exact hB
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, _⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, _, ⟨z, hzC, hw2z⟩⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 ha0 hb0 hc0 hab_ne hbc_ne hca_ne hab hbc
      hAsub hBsub hCsub hAB hAC hBC hxA huB hzC (hA_adj x hxA) (hC_adj z hzC)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1x hw1u hw2u hw2z
  have hV_disj_AC_BC : Disjoint V_AC V_BC := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨huAC, w1, hw1, hw1u⟩ := mem_filter.mp hu1; obtain ⟨huBC, w2, hw2, hw2u⟩ := mem_filter.mp hu2
    have hw12 : w1 ≠ w2 := fun h => (Finset.disjoint_left.mp hM2_disj_AC_BC) hw1 (h ▸ hw2)
    have huC : u ∈ C := by
      rcases mem_union.mp huAC with hA | hC
      · rcases mem_union.mp huBC with hB | hC
        · exact ((Finset.disjoint_left.mp hAB) hA hB).elim
        · exact hC
      · exact hC
    obtain ⟨hw1M2, ⟨x, hxA, hw1x⟩, _⟩ := mem_filter.mp hw1
    obtain ⟨hw2M2, ⟨y, hyB, hw2y⟩, _⟩ := mem_filter.mp hw2
    exact c8_no_pivot hno8 h01 h012 ha0 hc0 hb0 hca_ne.symm hbc_ne.symm hab_ne.symm hca.symm hbc.symm
      hAsub hCsub hBsub hAC hAB hBC.symm hxA huC hyB (hA_adj x hxA) (hB_adj y hyB)
      (mem_filter.mp hw1M2).1 (mem_filter.mp hw2M2).1 hw12 hw1x hw1u hw2u hw2y
  have hV_sum_le6 : V_AB.card + V_AC.card + V_BC.card ≤ 6 := by
    have hsub : V_AB ∪ V_AC ∪ V_BC ⊆ L1 := Finset.union_subset (Finset.union_subset
      ((Finset.filter_subset _ _).trans (Finset.union_subset hAsub hBsub))
      ((Finset.filter_subset _ _).trans (Finset.union_subset hAsub hCsub)))
      ((Finset.filter_subset _ _).trans (Finset.union_subset hBsub hCsub))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hV_disj_AB_BC, hV_disj_AC_BC⟩)] at hc
    rw [Finset.card_union_of_disjoint hV_disj_AB_AC, hL1_card] at hc; exact hc
  have hM2_sub : M2 ⊆ L2 := Finset.filter_subset _ _
  have hAB_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub a b A B ha0 hb0 hab_ne hAsub hBsub hAB hA_card hB_card hA_adj hB_adj
  have hAC_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub a c A C ha0 hc0 hca_ne.symm hAsub hCsub hAC hA_card hC_card hA_adj hC_adj
  have hBC_b := bip_twoport_bound H hc4 hno8 h01 h012 hM2_sub b c B C hb0 hc0 hbc_ne hBsub hCsub hBC hB_card hC_card hB_adj hC_adj
  have hc1C : c1 ∈ C := by rw [hC_eq]; simp
  have hc2C : c2 ∈ C := by rw [hC_eq]; simp
  by_cases hc12 : H.Adj c1 c2
  · have hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 2 := by
      intro z hz
      have hsub : ∀ z1 z2, z1 ∈ C → z2 ∈ C → z1 ≠ z2 → H.Adj z1 z2 →
          H.neighborFinset z1 ∩ (L0 ∪ L1) = {c, z2} := by
        intro z1 z2 hz1 hz2 hne_z hzz
        ext w; simp only [mem_inter, H.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz1w, hwS⟩
          rcases mem_union.mp hwS with hwL0 | hwL1
          · simp only [L0, mem_insert, mem_singleton] at hwL0
            rcases hwL0 with rfl | rfl | rfl
            · exact ((hno_C_ab z1 hz1).1 hz1w).elim
            · exact ((hno_C_ab z1 hz1).2 hz1w).elim
            · exact Or.inl rfl
          · rcases mem_union.mp hwL1 with hwAB | hwC
            · rcases mem_union.mp hwAB with hwA | hwB
              · exact (hno_AC_edge w hwA z1 hz1 hz1w.symm).elim
              · exact (hno_BC_edge w hwB z1 hz1 hz1w.symm).elim
            · rw [hC_eq] at hwC hz1 hz2; simp only [mem_insert, mem_singleton] at hwC hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> rcases hwC with rfl | rfl
              · exact (hne_z rfl).elim
              · exact (hne_z rfl).elim
              · exact (H.loopless.irrefl _ hz1w).elim
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact (H.loopless.irrefl _ hz1w).elim
              · exact (hne_z rfl).elim
              · exact (hne_z rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨(hC_adj z1 hz1).symm, mem_union_left _ hc0⟩
          · exact ⟨hzz, mem_union_right _ (hCsub hz2)⟩
      have hL2_eq : H.neighborFinset z ∩ L2 = H.neighborFinset z \ (L0 ∪ L1) := by
        ext w; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
        exact ⟨fun ⟨hzw, hwS, _⟩ => ⟨hzw, hwS⟩, fun ⟨hzw, hwS⟩ => ⟨hzw, hwS, z, hCsub hz, hzw.symm⟩⟩
      rw [hL2_eq]
      have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset z) (L0 ∪ L1)
      rw [card_neighborFinset_eq_degree, h4 z] at hadd
      rw [hC_eq] at hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz
      · have hne2 : c ≠ c2 := fun h => (Finset.disjoint_left.mp h01) hc0 (h ▸ hCsub hc2C)
        rw [hz] at hadd ⊢
        rw [hsub c1 c2 hc1C hc2C hc12_ne hc12, card_pair hne2] at hadd; omega
      · have hne1 : c ≠ c1 := fun h => (Finset.disjoint_left.mp h01) hc0 (h ▸ hCsub hc1C)
        rw [hz] at hadd ⊢
        rw [hsub c2 c1 hc2C hc1C hc12_ne.symm hc12.symm, card_pair hne1] at hadd; omega
    exact leaf_case_thirty_three H hc4 hno8 hab_ne hbc_ne hca_ne hab hbc hca ha0 hb0 hc0
      h01 h012 h0123 hS0123_card hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
      hc12_ne hC_eq hc12 hA_adj hB_adj hC_adj hdeg_A_L2 hdeg_B_L2 hdeg_C_L2 hL2_par hL2_nbrs_split
      hL1_deg_split hle1_A hle1_B hle1_C hL2_degL1_bounds rfl rfl rfl hM_eq_M23 hM_card_eq
      hL2_card_formula hM_two h3port_iso rfl rfl rfl rfl rfl rfl hM2_card_sum hM2_disj_AC_BC
      hV_disj_AB_AC hV_disj_AB_BC hAB_b hAC_b hBC_b hcross hdeg_L2_le2 hmrule_L2
  · have hdeg_C_L2 : ∀ z ∈ C, (H.neighborFinset z ∩ L2).card = 3 := by
      intro z hz
      have hno_CC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y := by
        intro x hx y hy hxy
        rw [hC_eq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact H.loopless.irrefl _ hxy
        · exact hc12 hxy
        · exact hc12 hxy.symm
        · exact H.loopless.irrefl _ hxy
      have hsub : H.neighborFinset z ∩ (L0 ∪ L1) = {c} := by
        ext w; simp only [mem_inter, H.mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨hzw, hwS⟩
          rcases mem_union.mp hwS with hwL0 | hwL1
          · simp only [L0, mem_insert, mem_singleton] at hwL0
            rcases hwL0 with rfl | rfl | rfl
            · exact ((hno_C_ab z hz).1 hzw).elim
            · exact ((hno_C_ab z hz).2 hzw).elim
            · rfl
          · rcases mem_union.mp hwL1 with hwAB | hwC
            · rcases mem_union.mp hwAB with hwA | hwB
              · exact (hno_AC_edge w hwA z hz hzw.symm).elim
              · exact (hno_BC_edge w hwB z hz hzw.symm).elim
            · exact (hno_CC z hz w hwC hzw).elim
        · rintro rfl; exact ⟨(hC_adj z hz).symm, mem_union_left _ hc0⟩
      have hL2_eq : H.neighborFinset z ∩ L2 = H.neighborFinset z \ (L0 ∪ L1) := by
        ext w; simp only [L2, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, H.mem_neighborFinset]
        exact ⟨fun ⟨hzw, hwS, _⟩ => ⟨hzw, hwS⟩, fun ⟨hzw, hwS⟩ => ⟨hzw, hwS, z, hCsub hz, hzw.symm⟩⟩
      rw [hL2_eq]
      have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset z) (L0 ∪ L1)
      rw [hsub, card_singleton, card_neighborFinset_eq_degree, h4 z] at hadd; omega
    exact iso_case_thirty_three H hc4 hno8 hab_ne hbc_ne hca_ne hab hbc hca ha0 hb0 hc0
      h01 h012 hS0123_card hAB hAC hBC hA_card hB_card hC_card hAsub hBsub hCsub rfl
      hA_adj hB_adj hC_adj hdeg_A_L2 hdeg_B_L2 hdeg_C_L2 hL2_par hL2_nbrs_split hL2_degL1_bounds
      rfl rfl rfl rfl hM_eq_M23 hM_card_eq hL2_card_formula h3port_iso rfl rfl rfl hM2_card_sum
      hV_sum_le6 hAB_b hAC_b hBC_b hdeg_L2_le2 hmrule_L2
end W2QuarticC5TriOrder

namespace W2C5TriGlue
open SimpleGraph Finset
theorem walk_ge4_of_no_short_paths
    {W : Type*} {H : SimpleGraph W} {u v : W}
    (hne : u ≠ v) (hn1 : ¬ H.Adj u v)
    (hn2 : ∀ w : W, ¬ (H.Adj u w ∧ H.Adj w v))
    (hn3 : ∀ w z : W, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v)) :
    ∀ p : H.Walk u v, 4 ≤ p.length := by
  intro p
  match p with
  | .nil => exact (hne rfl).elim
  | .cons h1 .nil => exact (hn1 h1).elim
  | .cons h1 (.cons h2 .nil) => exact (hn2 _ ⟨h1, h2⟩).elim
  | .cons h1 (.cons h2 (.cons h3 .nil)) => exact (hn3 _ _ ⟨h1, h2, h3⟩).elim
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp
private lemma walk_split_getVert
    {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (p : H.Walk u v) (i : ℕ), i ≤ p.length →
      (∃ q1 : H.Walk u (p.getVert i), q1.length = i) ∧
      (∃ q2 : H.Walk (p.getVert i) v, q2.length = p.length - i)
  | _, _, .nil, 0, _ => ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons h q, 0, _ => ⟨⟨.nil, rfl⟩, ⟨.cons h q, rfl⟩⟩
  | _, _, .cons h q, i + 1, hi => by
    have hi' : i ≤ q.length := by simp at hi; omega
    obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := walk_split_getVert q i hi'
    refine ⟨⟨.cons h q1, by simp [hq1]⟩, ⟨q2, ?_⟩⟩
    simp only [Walk.length_cons, Nat.add_sub_add_right]
    exact hq2
theorem exists_induced_p5_of_dist_ge4
    {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected)
    (hdist : ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) :
    ∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4 := by
  classical
  obtain ⟨u, v, huv⟩ := hdist
  have hex : ∃ n : ℕ, ∃ p : H.Walk u v, p.length = n := by
    obtain ⟨p⟩ := hconn u v
    exact ⟨p.length, p, rfl⟩
  let d := Nat.find hex
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin : ∀ q : H.Walk u v, d ≤ q.length := fun q => Nat.find_min' hex ⟨q, rfl⟩
  have hd4 : 4 ≤ d := by dsimp only [d]; rw [← hp]; exact huv p
  have hne_ij : ∀ i j : ℕ, i < j → j ≤ 4 → p.getVert i ≠ p.getVert j := by
    intro i j hij hj4 heq
    obtain ⟨⟨q1, hq1⟩, _⟩ := walk_split_getVert p i (by omega)
    obtain ⟨_, ⟨q2, hq2⟩⟩ := walk_split_getVert p j (by omega)
    let q : H.Walk u v := q1.append (q2.copy heq.symm rfl)
    have hq_len : q.length = i + (p.length - j) := by
      dsimp only [q]
      rw [Walk.length_append, Walk.length_copy, hq1, hq2]
    have hle := hmin q
    omega
  have hno_chord : ∀ i j : ℕ, i + 2 ≤ j → j ≤ 4 → ¬ H.Adj (p.getVert i) (p.getVert j) := by
    intro i j hij hj4 hadj
    obtain ⟨⟨q1, hq1⟩, _⟩ := walk_split_getVert p i (by omega)
    obtain ⟨_, ⟨q2, hq2⟩⟩ := walk_split_getVert p j (by omega)
    let q : H.Walk u v := q1.append (Walk.cons hadj q2)
    have hq_len : q.length = i + (1 + (p.length - j)) := by
      dsimp only [q]
      rw [Walk.length_append, Walk.length_cons, hq1, hq2]
      omega
    have hle := hmin q
    omega
  refine ⟨p.getVert 0, p.getVert 1, p.getVert 2, p.getVert 3, p.getVert 4, ?_,
    p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega),
    p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega),
    hno_chord 0 2 (by omega) (by omega), hno_chord 0 3 (by omega) (by omega),
    hno_chord 0 4 (by omega) (by omega), hno_chord 1 3 (by omega) (by omega),
    hno_chord 1 4 (by omega) (by omega), hno_chord 2 4 (by omega) (by omega)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hne_ij 0 1 (by omega) (by omega), hne_ij 0 2 (by omega) (by omega),
      hne_ij 0 3 (by omega) (by omega), hne_ij 0 4 (by omega) (by omega)⟩,
    ⟨hne_ij 1 2 (by omega) (by omega), hne_ij 1 3 (by omega) (by omega),
      hne_ij 1 4 (by omega) (by omega)⟩,
    ⟨hne_ij 2 3 (by omega) (by omega), hne_ij 2 4 (by omega) (by omega)⟩,
    hne_ij 3 4 (by omega) (by omega)⟩
theorem isolated_tri_vert_of_degT2
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v : W, T.Adj u v ↔ H.Adj u v ∧ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (hdeg : T.degree a = 2) :
    ∀ u v : W, H.Adj a u → H.Adj a v → H.Adj u v → ({u, v} : Finset W) = {b, c} := by
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hpair_eq : T.neighborFinset a = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [T.mem_neighborFinset, hT]
      rcases hx with rfl | rfl
      · exact ⟨hab, c, hca.symm, hbc.symm⟩
      · exact ⟨hca.symm, b, hab, hbc⟩
    · rw [card_neighborFinset_eq_degree, hdeg, card_pair hbc_ne]
  intro u v hau hav huv
  have hu : u ∈ ({b, c} : Finset W) := by
    rw [← hpair_eq, T.mem_neighborFinset, hT]; exact ⟨hau, v, hav, huv.symm⟩
  have hv : v ∈ ({b, c} : Finset W) := by
    rw [← hpair_eq, T.mem_neighborFinset, hT]; exact ⟨hav, u, hau, huv⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [card_pair hbc_ne, card_pair (H.ne_of_adj huv)]
theorem no_bowtie_of_degT_le2
    {W : Type*} [Fintype W] [DecidableEq W]
    (H T : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hT : ∀ u v : W, T.Adj u v ↔ H.Adj u v ∧ ∃ w : W, H.Adj u w ∧ H.Adj w v)
    (hdeg : ∀ v : W, T.degree v = 0 ∨ T.degree v = 2) :
    ∀ v a b c d : W,
      H.Adj v a → H.Adj v b → H.Adj a b →
      H.Adj v c → H.Adj v d → H.Adj c d →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  intro v a b c d hva hvb hab hvc hvd hcd
  have hTva : T.Adj v a := (hT v a).mpr ⟨hva, b, hvb, hab.symm⟩
  have hdeg2 : T.degree v = 2 := by
    rcases hdeg v with h0 | h2
    · exfalso
      have hpos : 0 < T.degree v := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (T.mem_neighborFinset v a).mpr hTva⟩
      omega
    · exact h2
  have hpair := isolated_tri_vert_of_degT2 H T hT hva hab hvb.symm hdeg2 c d hvc hvd hcd
  have hc_in : c ∈ ({a, b} : Finset W) := by rw [← hpair]; simp
  have hd_in : d ∈ ({a, b} : Finset W) := by rw [← hpair]; simp
  have hcd_ne : c ≠ d := H.ne_of_adj hcd
  simp only [mem_insert, mem_singleton] at hc_in hd_in
  rcases hc_in with rfl | rfl <;> rcases hd_in with rfl | rfl
  · exact (hcd_ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd_ne rfl).elim
end W2C5TriGlue

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset

/-- Connected bridgeless 4-regular `C₄, C₈, C₁₆`-free graph containing `C₅`, a claw,
diameter at least 4, an induced `P₅`, and no free non-adjacent involution, where every vertex
lies in a unique triangle (`T.degree = 2, U.degree = 2`): contracting disjoint triangles gives
a connected 6-regular quotient `Q` on `m ≥ 38` vertices (`3 ∣ |W|`, `114 ≤ |W|`) with unique
`U`-edge lifts and all `U`-cycles of length at least 5 and not a power of 2, lifting
the target to `5 ≤ k`. -/
def H1 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, T.degree v = 2 ∧ U.degree v = 2) →
    3 ∣ Fintype.card W → 114 ≤ Fintype.card W →
    (∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      38 ≤ m ∧ 3 * m = Fintype.card W ∧ Q.Connected ∧ (∀ v, Q.degree v = 6) ∧
      (∀ i, (univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ u v, q u = q v ↔ u = v ∨ T.Adj u v) ∧
      (∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ U.Adj u v) ∧
      (∀ i j, Q.Adj i j → ∃! p : W × W, q p.1 = i ∧ q p.2 = j ∧ U.Adj p.1 p.2)) →
    (∀ (v : W) (w : U.Walk v v), w.IsCycle → 5 ≤ w.length ∧ ∀ k : ℕ, w.length ≠ 2 ^ k) →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-free 4-regular `C₄, C₈, C₁₆`-free graph containing `C₅`, a claw,
diameter at least 4, an induced `P₅`, and no free non-adjacent involution, containing both a
triangle and a triangle-free vertex: layer-3 multi-port counting around an isolated triangle
gives `33 ≤ |W|`, and contracting all disjoint triangles yields a connected mixed quotient `Q`
on `m ≥ 12` vertices with degrees in `{4, 6}`, `3 * |deg=6| + |deg=4| = |W|`, triangle degree
sum at least 16, and every 4-cycle containing a degree-6 vertex, lifting the target to `5 ≤ k`. -/
def H2 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2)) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) → (∃ v : W, T.degree v = 0 ∧ U.degree v = 4) →
    33 ≤ Fintype.card W →
    (∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (_ : DecidableRel Q.Adj) (q : W → Fin m),
      12 ≤ m ∧ Q.Connected ∧ (∀ v, Q.degree v = 4 ∨ Q.degree v = 6) ∧ (∃ v, Q.degree v = 6) ∧ (∃ v, Q.degree v = 4) ∧
      3 * (univ.filter fun v => Q.degree v = 6).card + (univ.filter fun v => Q.degree v = 4).card = Fintype.card W ∧
      (∀ i, Q.degree i = 6 ↔ (univ.filter fun x : W => q x = i).card = 3) ∧
      (∀ i, Q.degree i = 4 ↔ (univ.filter fun x : W => q x = i).card = 1) ∧
      (∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ u v : W, q u = i ∧ q v = j ∧ H.Adj u v) ∧
      (∀ i1 i2 i3, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i1 → 16 ≤ Q.degree i1 + Q.degree i2 + Q.degree i3) ∧
      (∀ i1 i2 i3 i4, Q.Adj i1 i2 → Q.Adj i2 i3 → Q.Adj i3 i4 → Q.Adj i4 i1 → i1 ≠ i3 → i2 ≠ i4 →
        Q.degree i1 = 6 ∨ Q.degree i2 = 6 ∨ Q.degree i3 = 6 ∨ Q.degree i4 = 6)) →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧ H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧ ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-containing 4-regular `C₄, C₈, C₁₆`-free graph containing `C₅`,
a claw, diameter at least 4, an induced `P₅`, and no free non-adjacent involution, where every
vertex lies in a triangle: `T` is a triangular cactus with an explicit leaf triangle, no `U`-edge
lies within a `T`-component, at most one `U`-edge joins any two distinct `T`-components, and
layer-3 multi-port counting around the leaf triangle gives `33 ≤ |W|`, lifting target to `5 ≤ k`. -/
def H3 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0)) →
    (∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3) →
    (∀ u v, T.Reachable u v → ¬ U.Adj u v) →
    (∀ u1 u2 v1 v2, ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      T.degree a = 2 ∧ T.degree b = 2 ∧ T.degree c = 4) →
    33 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless bowtie-containing 4-regular `C₄, C₈, C₁₆`-free graph containing `C₅`,
a claw, diameter at least 4, an induced `P₅`, and no free non-adjacent involution, containing
both a bowtie and a triangle-free vertex: `T` is a triangular cactus with an explicit leaf
triangle, no `U`-edge lies within a `T`-component, at most one `U`-edge joins any two distinct
`T`-components, and layer-3 multi-port counting around the leaf triangle gives `33 ≤ |W|`,
lifting the target to `5 ≤ k`. -/
def H4 : Prop :=
  ∀ (W : Type) (H T U : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    [DecidableRel T.Adj] [DecidableRel U.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H → ¬ cycleGraph 8 ⊑ H → ¬ cycleGraph 16 ⊑ H →
    (∀ ⦃u v : W⦄, H.Adj u v → ¬ H.IsBridge s(u, v)) →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∀ u v, T.Adj u v ↔ H.Adj u v ∧ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ u v, U.Adj u v ↔ H.Adj u v ∧ ¬ ∃ w, H.Adj u w ∧ H.Adj w v) →
    (∀ v, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2) ∨
      (T.degree v = 4 ∧ U.degree v = 0)) →
    (∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3) →
    (∀ u v, T.Reachable u v → ¬ U.Adj u v) →
    (∀ u1 u2 v1 v2, ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
      U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2) →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      T.degree a = 2 ∧ T.degree b = 2 ∧ T.degree c = 4) →
    (∃ v : W, T.degree v = 0 ∧ U.degree v = 4) →
    33 ≤ Fintype.card W →
    (∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length) →
    (∃ v0 v1 v2 v3 v4 : W, [v0, v1, v2, v3, v4].Nodup ∧
      H.Adj v0 v1 ∧ H.Adj v1 v2 ∧ H.Adj v2 v3 ∧ H.Adj v3 v4 ∧
      ¬ H.Adj v0 v2 ∧ ¬ H.Adj v0 v3 ∧ ¬ H.Adj v0 v4 ∧
      ¬ H.Adj v1 v3 ∧ ¬ H.Adj v1 v4 ∧ ¬ H.Adj v2 v4) →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 W H _ _ hconn h4 hbridge htri hc4 hno8 _hedge hclaw hdiam _h18 hinv h5
  classical
  haveI : Nonempty W := hconn.nonempty
  by_cases hpow : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H
  · exact hpow
  · exfalso
    have hnopow : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ H := by
      intro k hk hcyc
      exact hpow ⟨k, hk, hcyc⟩
    have hno16 : ¬ cycleGraph 16 ⊑ H := hnopow 4 (by omega)
    have hdist : ∃ u v : W, ∀ p : H.Walk u v, 4 ≤ p.length := by
      obtain ⟨u, v, hne, hn1, hn2, hn3⟩ := hdiam
      exact ⟨u, v, W2C5TriGlue.walk_ge4_of_no_short_paths hne hn1 hn2 hn3⟩
    have hp5 := W2C5TriGlue.exists_induced_p5_of_dist_ge4 hconn hdist
    obtain ⟨T, U, hT, hU⟩ := W2QuarticTri.exists_tri_nontri_graphs (G := H)
    have htri_deg : ∀ v : W,
        (T.degree v = 0 ∧ U.degree v = 4) ∨
        (T.degree v = 2 ∧ U.degree v = 2) ∨
        (T.degree v = 4 ∧ U.degree v = 0) := by
      intro v
      rcases W2LeafTriNoC5.vertex_trichotomy H T U h4 hc4 hT hU v with
        ⟨h0, h4', _⟩ | ⟨h2, h2', _⟩ | ⟨h4', h0, _⟩
      · exact Or.inl ⟨h0, h4'⟩
      · exact Or.inr (Or.inl ⟨h2, h2'⟩)
      · exact Or.inr (Or.inr ⟨h4', h0⟩)
    by_cases hbow : ∃ v : W, T.degree v = 4
    · have hcactus : ∀ (v : W) (w : T.Walk v v), w.IsCycle → w.length = 3 :=
        fun v w hw => W2LeafTriNoC5.no_cycle_ge_four_in_T_of_no_pow2 H T hc4 hT
          (fun k hk => hnopow k (by omega)) v w hw
      have hnoU_in : ∀ u v : W, T.Reachable u v → ¬ U.Adj u v :=
        W2CactusQuotient.no_U_edge_within_T_component H T U hT hU hc4 hnopow
      have huniqU : ∀ u1 u2 v1 v2 : W,
          ¬ T.Reachable u1 v1 → T.Reachable u1 u2 → T.Reachable v1 v2 →
          U.Adj u1 v1 → U.Adj u2 v2 → u1 = u2 ∧ v1 = v2 :=
        W2CactusQuotient.unique_U_edge_between_T_components H T U hT hU hc4 hnopow
      have hleaf : ∃ x y z : W, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧
          T.degree x = 2 ∧ T.degree y = 2 ∧ T.degree z = 4 :=
        W2LeafTriNoC5.exists_leaf_triangle_of_bowtie_general H T U h4 hc4 hT hU
          (fun k hk => hnopow k (by omega)) hbow
      obtain ⟨x, y, z, hxy, hyz, hzx, hdegx, hdegy, hdegz⟩ := hleaf
      have hiso_x := W2C5TriGlue.isolated_tri_vert_of_degT2 H T hT hxy hyz hzx hdegx
      have hiso_y := W2C5TriGlue.isolated_tri_vert_of_degT2 H T hT hxy.symm hzx.symm hyz.symm hdegy
      have h33 : 33 ≤ Fintype.card W :=
        W2QuarticC5TriOrder.thirty_three_of_leaf_or_isolated_triangle H h4 hc4 hno8
          x y z hxy hyz hzx hiso_x hiso_y
      by_cases htfv : ∃ v : W, T.degree v = 0 ∧ U.degree v = 4
      · obtain ⟨k, hk5, hcyc⟩ := hH4 W H T U hconn h4 hc4 h5 hno8 hno16 hbridge hinv hclaw
          hT hU htri_deg hcactus hnoU_in huniqU ⟨x, y, z, hxy, hyz, hzx, hdegx, hdegy, hdegz⟩
          htfv h33 hdist hp5
        exact hnopow k (by omega) hcyc
      · have hdeg_24 : ∀ v : W, (T.degree v = 2 ∧ U.degree v = 2) ∨ (T.degree v = 4 ∧ U.degree v = 0) := by
          intro v
          rcases htri_deg v with h04 | h22 | h40
          · exact (htfv ⟨v, h04⟩).elim
          · exact Or.inl h22
          · exact Or.inr h40
        obtain ⟨k, hk5, hcyc⟩ := hH3 W H T U hconn h4 hc4 h5 hno8 hno16 hbridge hinv hclaw
          hT hU hdeg_24 hcactus hnoU_in huniqU ⟨x, y, z, hxy, hyz, hzx, hdegx, hdegy, hdegz⟩
          h33 hdist hp5
        exact hnopow k (by omega) hcyc
    · have hdeg_02 : ∀ v : W, (T.degree v = 0 ∧ U.degree v = 4) ∨ (T.degree v = 2 ∧ U.degree v = 2) := by
        intro v
        rcases htri_deg v with h04 | h22 | ⟨h4', _⟩
        · exact Or.inl h04
        · exact Or.inr h22
        · exact (hbow ⟨v, h4'⟩).elim
      by_cases htfv : ∃ v : W, T.degree v = 0 ∧ U.degree v = 4
      · obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
        have hdeg2_of_tri : ∀ u v w : W, H.Adj u v → H.Adj v w → H.Adj w u → T.degree u = 2 := by
          intro u v w huv hvw hwu
          have hTuv : T.Adj u v := (hT u v).mpr ⟨huv, w, hwu.symm, hvw.symm⟩
          have hpos : 0 < T.degree u := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset u v).mpr hTuv⟩
          rcases hdeg_02 u with ⟨h0, _⟩ | ⟨h2, _⟩ <;> omega
        have hiso_a := W2C5TriGlue.isolated_tri_vert_of_degT2 H T hT hab hbc hca
          (hdeg2_of_tri a b c hab hbc hca)
        have hiso_b := W2C5TriGlue.isolated_tri_vert_of_degT2 H T hT hab.symm hca.symm hbc.symm
          (hdeg2_of_tri b c a hbc hca hab)
        have h33 : 33 ≤ Fintype.card W :=
          W2QuarticC5TriOrder.thirty_three_of_leaf_or_isolated_triangle H h4 hc4 hno8
            a b c hab hbc hca hiso_a hiso_b
        have hno_bow := W2C5TriGlue.no_bowtie_of_degT_le2 H T hT (fun v => by
          rcases hdeg_02 v with ⟨h0, _⟩ | ⟨h2, _⟩
          · exact Or.inl h0
          · exact Or.inr h2)
        have htfv_adj : ∃ v : W, ∀ x y : W, H.Adj v x → H.Adj v y → ¬ H.Adj x y := by
          obtain ⟨v, h0, _⟩ := htfv
          refine ⟨v, fun x y hvx hvy hxy => ?_⟩
          have hTvx : T.Adj v x := (hT v x).mpr ⟨hvx, y, hvy, hxy.symm⟩
          have hpos : 0 < T.degree v := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (T.mem_neighborFinset v x).mpr hTvx⟩
          omega
        obtain ⟨m, Q, instQ, q, hQ_conn, hQ_deg, hQ_has6, hQ_has4, hcard_mix,
            hf6, hf4, hQadj, hQtri, hQc4⟩ :=
          W2MixedC5Quotient.exists_mixed_quotient_c5 H hconn h4 hc4 hno8 hno_bow
            ⟨a, b, c, hab, hbc, hca⟩ htfv_adj
        let _ := instQ
        have hm12 : 12 ≤ m := by
          have hle6 : (univ.filter fun v : Fin m => Q.degree v = 6).card +
              (univ.filter fun v : Fin m => Q.degree v = 4).card ≤ m := by
            have hdisj : Disjoint (univ.filter fun v : Fin m => Q.degree v = 6)
                (univ.filter fun v : Fin m => Q.degree v = 4) := by
              rw [Finset.disjoint_left]; intro v h6 h4'
              have := (mem_filter.mp h6).2; have := (mem_filter.mp h4').2; omega
            rw [← Finset.card_union_of_disjoint hdisj]
            simpa using Finset.card_le_univ ((univ.filter fun v : Fin m => Q.degree v = 6) ∪
              (univ.filter fun v : Fin m => Q.degree v = 4))
          have hpos4 : 1 ≤ (univ.filter fun v : Fin m => Q.degree v = 4).card := by
            obtain ⟨v0, hv0⟩ := hQ_has4
            exact Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, hv0⟩⟩
          omega
        obtain ⟨k, hk5, hcyc⟩ := hH2 W H T U hconn h4 hc4 h5 hno8 hno16 hbridge hinv
          hT hU hdeg_02 ⟨a, b, c, hab, hbc, hca⟩ htfv h33
          ⟨m, Q, instQ, q, hm12, hQ_conn, hQ_deg, hQ_has6, hQ_has4, hcard_mix,
            hf6, hf4, hQadj, hQtri, hQc4⟩ hdist hp5
        exact hnopow k (by omega) hcyc
      · have hdeg22 : ∀ v : W, T.degree v = 2 ∧ U.degree v = 2 := by
          intro v
          rcases hdeg_02 v with h04 | h22
          · exact (htfv ⟨v, h04⟩).elim
          · exact h22
        obtain ⟨m, Q, instQ, q, hm_pos, hcard_eq, hQ_conn, hfiber_card, hq_T_iff, hQ_deg,
            hQ_adj_U, hQ_uniq_U, hswitch, hU_cyc⟩ :=
          W2QuarticC5CycleLift.exists_quotient_with_cycle_switch_bounds_c5
            H T U hconn h4 hc4 hT hU hdeg22 (fun k hk => hnopow k (by omega))
        let _ := instQ
        have hm38 : 38 ≤ m :=
          W2QuarticC5OrderH1Upgrade.thirty_eight_of_quotient_c5
            H T U Q q hm_pos hfiber_card hq_T_iff hQ_deg hQ_uniq_U
            (fun v => (hdeg22 v).2) (fun u v h => ((hT u v).mp h).1)
            (fun u v h => ((hU u v).mp h).1) hno8 hswitch
        have hdiv3 : 3 ∣ Fintype.card W := ⟨m, hcard_eq.symm⟩
        have h114 : 114 ≤ Fintype.card W := by omega
        obtain ⟨k, hk5, hcyc⟩ := hH1 W H T U hconn h4 hc4 h5 hno8 hno16 hbridge hinv hclaw
          hT hU hdeg22 hdiv3 h114
          ⟨m, Q, instQ, q, hm38, hcard_eq, hQ_conn, hQ_deg, hfiber_card, hq_T_iff,
            hQ_adj_U, hQ_uniq_U⟩
          hU_cyc hdist hp5
        exact hnopow k (by omega) hcyc

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H1_R1
