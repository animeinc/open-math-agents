import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R3
import Mathlib.Tactic

/-!
# Certifying the triangular heptagon case with bounded families of hexagons

Delete the hull corners from a repair hexagon. The remaining support is either a
five-set at one corner or a four-set at two corners. In the second case every
pair in the support sees the two corners on the same side of its line.

If no interior point hits every four-set repair, one four-set and four other
four-sets certify all but at most sixteen ordered pairs of deletions. Otherwise
puncture a point hitting every four-set repair. One five-set and five more
five-sets, all missing the puncture, leave at most twenty-five ordered pairs.
Only these remaining pairs need individual repairs. This replaces the original
435 two-point deletions by local certificates while retaining the three radial
witnesses. The output heptagon is checked via the triples at a single anchor.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H1_R1
open Finset

private theorem quad_product (a b c d e f p q r s : ℚ) :
    (a*b*d*p) * (a*c*e*q) * (b*c*f*r) * (d*e*f*s) =
      (a*b*c*d*e*f)^2 * (p*q*r*s) := by ring

set_option maxHeartbeats 1000000 in
private theorem anchored_finish :
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Anch (r : Point) (W : Finset Point) := ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z
  ∀ (M : Finset Point), GP M →
    (∃ r ∈ M, ∃ W ⊆ M, r ∉ W ∧ W.card = 6 ∧ Anch r W) →
      ∃ V ⊆ M, V.card = 7 ∧ Poly V := by
  intro Point det quad Poly GP Anch
  have swap₁ (a b c : Point) : det b a c = -det a b c := by unfold det; ring
  have swap₂ (a b c : Point) : det a c b = -det a b c := by unfold det; ring
  have qswap₁ (a b c d : Point) : quad b a c d = quad a b c d := by
    simp only [quad, swap₁ a b c, swap₁ a b d]; ring
  have qswap₂ (a b c d : Point) : quad a c b d = quad a b c d := by
    simp only [quad, swap₂ a b c, swap₁ b c d]; ring
  have qswap₃ (a b c d : Point) : quad a b d c = quad a b c d := by
    simp only [quad, swap₂ a c d, swap₂ b c d]; ring

  have insert_test {W : Finset Point} {r : Point} (old : Poly W)
      (new : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z) : Poly (insert r W) := by
    have atFirst (x y z : Point) (hx : x ∈ insert r W) (hy : y ∈ insert r W)
        (hz : z ∈ insert r W) : 0 ≤ quad r x y z := by
      rcases Finset.mem_insert.mp hx with rfl | hxw
      · simp [quad, det]
      rcases Finset.mem_insert.mp hy with rfl | hyw
      · simp [quad, det]
      rcases Finset.mem_insert.mp hz with rfl | hzw
      · simp [quad, det]
      exact new x hxw y hyw z hzw
    intro a ha b hb c hc d hd
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact atFirst _ _ _ hb hc hd
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [qswap₁ b a c d]; exact atFirst _ _ _ ha hc hd
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [qswap₂ a c b d, qswap₁ c a b d]; exact atFirst _ _ _ ha hb hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rw [qswap₃ a b d c, qswap₂ a d b c, qswap₁ d a b c]; exact atFirst _ _ _ ha hb hc
    exact old a ha' b hb' c hc' d hd'

  have anchored_polygon {W : Finset Point} {r : Point} (hr : r ∉ W) (gp : GP (insert r W)) :
      Poly (insert r W) ↔ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z := by
    constructor
    · intro h x hx y hy z hz
      exact h r (Finset.mem_insert_self ..) x (Finset.mem_insert_of_mem hx)
        y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
    intro ok
    apply insert_test _ ok
    intro a ha b hb c hc d hd
    have nz (u v : Point) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) : det r u v ≠ 0 :=
      gp r (Finset.mem_insert_self ..) u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
        (fun e => hr (e ▸ hu)) (fun e => hr (e ▸ hv)) hne
    by_cases ab : a = b
    · subst b; simp [quad, det]
    by_cases ac : a = c
    · subst c; simp [quad, det]
    by_cases ad : a = d
    · subst d; simp [quad, det]
    by_cases bc : b = c
    · subst c; simp [quad, det]
    by_cases bd : b = d
    · subst d; simp [quad, det]
    by_cases cd : c = d
    · subst d; simp [quad, det, mul_comm]
    let f := det r a b * det r a c * det r a d * det r b c * det r b d * det r c d
    have fn : f ≠ 0 := by
      dsimp [f]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (nz a b ha hb ab) (nz a c ha hc ac)) (nz a d ha hd ad))
        (nz b c hb hc bc)) (nz b d hb hd bd)) (nz c d hc hd cd)
    have identity : quad r a b c * quad r a b d * quad r a c d * quad r b c d =
        f^2 * quad a b c d := quad_product _ _ _ _ _ _ _ _ _ _
    have pos := mul_nonneg (mul_nonneg (mul_nonneg (ok a ha b hb c hc) (ok a ha b hb d hd))
      (ok a ha c hc d hd)) (ok b hb c hc d hd)
    rw [identity] at pos
    exact nonneg_of_mul_nonneg_right pos (sq_pos_of_ne_zero fn)
  intro M general ex
  obtain ⟨r, hr, W, hw, miss, size, tests⟩ := ex
  have sub : insert r W ⊆ M := Finset.insert_subset hr hw
  have localGP : GP (insert r W) := fun a ha b hb c hc => general a (sub ha) b (sub hb) c (sub hc)
  refine ⟨insert r W, sub, ?_, (anchored_polygon miss localGP).mpr tests⟩
  rw [Finset.card_insert_of_notMem miss, size]

private lemma repair_dichotomy {α : Type*} [DecidableEq α] (X : Finset α) (s d : Finset α → Prop)
    (two : 2 ≤ X.card) (inside : ∀ W, s W ∨ d W → W ⊆ X)
    (repair : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∃ W, (s W ∨ d W) ∧ i ∉ W ∧ j ∉ W) :
    let tree (f : Finset α → Prop) := ∃ P, f P ∧ ∀ i ∈ P, ∃ Q, f Q ∧ i ∉ Q ∧
      ∀ j ∈ Q, ∃ W, (s W ∨ d W) ∧ i ∉ W ∧ j ∉ W
    (∃ x ∈ X, tree (fun P => s P ∧ x ∉ P)) ∨ tree d := by
  classical
  dsimp only
  obtain ⟨l, hl, r, hr, lr⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have leaves {P Q : Finset α} (i : α) (hi : i ∈ P) (hP : s P ∨ d P)
      (hQ : s Q ∨ d Q) (miss : i ∉ Q) :
      ∀ j ∈ Q, ∃ W, (s W ∨ d W) ∧ i ∉ W ∧ j ∉ W :=
    fun j hj => repair i (inside P hP hi) j (inside Q hQ hj) (fun eq => miss (eq ▸ hj))
  by_cases free : ∀ x ∈ X, ∃ P, d P ∧ x ∉ P
  · obtain ⟨P, hP, _⟩ := free l hl
    right
    refine ⟨P, hP, ?_⟩
    intro i hi
    obtain ⟨Q, hQ, miss⟩ := free i (inside P (Or.inr hP) hi)
    exact ⟨Q, hQ, miss, leaves i hi (Or.inr hP) (Or.inr hQ) miss⟩
  push Not at free
  obtain ⟨x, hx, hit⟩ := free
  have single (i : α) (hi : i ∈ X) (ne : x ≠ i) : ∃ P, s P ∧ x ∉ P ∧ i ∉ P := by
    obtain ⟨P, hP, nx, ni⟩ := repair x hx i hi ne
    exact ⟨P, hP.resolve_right (fun hd => nx (hit P hd)), nx, ni⟩
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ X, x ≠ y := by
    by_cases eq : x = l
    · exact ⟨r, hr, eq ▸ lr⟩
    · exact ⟨l, hl, eq⟩
  obtain ⟨P, hP, nx, _⟩ := single y hy ne
  left
  refine ⟨x, hx, P, ⟨hP, nx⟩, ?_⟩
  intro i hi
  obtain ⟨Q, hQ, xQ, miss⟩ := single i (inside P (Or.inl hP) hi) (fun eq => nx (eq ▸ hi))
  exact ⟨Q, ⟨hQ, xQ⟩, miss, leaves i hi (Or.inl hP) (Or.inl hQ) miss⟩

def H1 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let Anch (r : Point) (W : Finset Point) := ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z
  ∀ T U : Finset Point, ∀ a b c : Point, GP (T ∪ U) → T.card = 33 → U.card = 33 →
    Triangle (T ∪ U) a b c → a ∈ U → b ∈ U → c ∈ U →
    Radial 7 T a → Radial 7 T b → Radial 7 T c →
  let A : Finset Point := {a,b,c}
  let X := U \ A
  let Single (W : Finset Point) := W ⊆ X ∧ W.card = 5 ∧ ∃ r ∈ A, Anch r W
  let Double (W : Finset Point) := W ⊆ X ∧ W.card = 4 ∧
    ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ Anch r W ∧
      ∀ x ∈ W, ∀ y ∈ W, 0 ≤ det r x y * det s x y
  let Tree (f : Finset Point → Prop) := ∃ P, f P ∧ ∀ i ∈ P, ∃ Q, f Q ∧ i ∉ Q ∧
    ∀ j ∈ Q, ∃ W, (Single W ∨ Double W) ∧ i ∉ W ∧ j ∉ W
  (∃ x ∈ X, Tree (fun P => Single P ∧ x ∉ P)) →
  ∃ r ∈ T ∪ U, ∃ W ⊆ T ∪ U, r ∉ W ∧ W.card = 6 ∧ Anch r W

def H2 : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Triangle (M:Finset Point) (p q r:Point):Prop := Edge M p q ∧ Edge M q r ∧ Edge M r p
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  let Anch (r : Point) (W : Finset Point) := ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z
  ∀ T U : Finset Point, ∀ a b c : Point, GP (T ∪ U) → T.card = 33 → U.card = 33 →
    Triangle (T ∪ U) a b c → a ∈ U → b ∈ U → c ∈ U →
    Radial 7 T a → Radial 7 T b → Radial 7 T c →
  let A : Finset Point := {a,b,c}
  let X := U \ A
  let Single (W : Finset Point) := W ⊆ X ∧ W.card = 5 ∧ ∃ r ∈ A, Anch r W
  let Double (W : Finset Point) := W ⊆ X ∧ W.card = 4 ∧
    ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ Anch r W ∧
      ∀ x ∈ W, ∀ y ∈ W, 0 ≤ det r x y * det s x y
  let Tree (f : Finset Point → Prop) := ∃ P, f P ∧ ∀ i ∈ P, ∃ Q, f Q ∧ i ∉ Q ∧
    ∀ j ∈ Q, ∃ W, (Single W ∨ Double W) ∧ i ∉ W ∧ j ∉ W
  Tree Double →
  ∃ r ∈ T ∪ U, ∃ W ⊆ T ∪ U, r ∉ W ∧ W.card = 6 ∧ Anch r W

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.H1 := by
  classical
  intro first second
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.H1
  intro Point det quad Poly GP Edge Rooted OrderedPair Triangle ProperCorners TwoRepairs Radial
  intro T U a b c gp t33 u33 triangle au bu cu ra rb rc repairs
  let M := T ∪ U
  let A : Finset Point := {a,b,c}
  let X := U \ A
  let Anch (r : Point) (W : Finset Point) := ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, 0 ≤ quad r x y z
  let Single (W : Finset Point) := W ⊆ X ∧ W.card = 5 ∧ ∃ r ∈ A, Anch r W
  let Double (W : Finset Point) := W ⊆ X ∧ W.card = 4 ∧
    ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ Anch r W ∧ ∀ x ∈ W, ∀ y ∈ W, 0 ≤ det r x y * det s x y
  obtain ⟨eab, ebc, eca⟩ := triangle
  have tri : Triangle M a b c := ⟨eab, ebc, eca⟩
  have ab : a ≠ b := eab.2.2.1
  have bc : b ≠ c := ebc.2.2.1
  have ca : c ≠ a := eca.2.2.1
  have aSub : A ⊆ U := insert_subset au (insert_subset bu (singleton_subset_iff.mpr cu))
  have aCard : A.card = 3 := by simp [A, ab, bc, ca.symm]
  have two : 2 ≤ X.card := by rw [show X.card = U.card - A.card from card_sdiff_of_subset aSub, u33, aCard]; decide
  have rotSign (r s x : Point) : det s r x = -det r s x := by dsimp [det]; ring
  have ed (r s : Point) (hr : r ∈ A) (hs : s ∈ A) (ne : r ≠ s) : Edge M r s ∨ Edge M s r := by
    simp only [A, mem_insert, mem_singleton] at hr hs
    rcases hr with hr|hr|hr <;> rcases hs with hs|hs|hs <;> subst_vars <;> first
      | contradiction
      | exact Or.inl eab
      | exact Or.inl ebc
      | exact Or.inl eca
      | exact Or.inr eab
      | exact Or.inr ebc
      | exact Or.inr eca
  have side (r s : Point) (hr : r ∈ A) (hs : s ∈ A) (ne : r ≠ s)
      (x y : Point) (hx : x ∈ X) (hy : y ∈ X) : 0 < det r s x * det r s y := by
    have atEdge (u v : Point) (hu : u ∈ A) (hv : v ∈ A) (e : Edge M u v)
        (z : Point) (hz : z ∈ X) : 0 < det u v z := by
      obtain ⟨zu,za⟩ := mem_sdiff.mp hz
      exact e.2.2.2 z (mem_union_right _ zu) (fun eq => za (eq ▸ hu)) (fun eq => za (eq ▸ hv))
    rcases ed r s hr hs ne with e | e
    · exact mul_pos (atEdge r s hr hs e x hx) (atEdge r s hr hs e y hy)
    · rw [rotSign s r x, rotSign s r y, neg_mul_neg]
      exact mul_pos (atEdge s r hs hr e x hx) (atEdge s r hs hr e y hy)
  have repair : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∃ W, (Single W ∨ Double W) ∧ i ∉ W ∧ j ∉ W := by
    intro i hi j hj ij
    let Z : Finset Point := {i,j}
    have zsub : Z ⊆ U := insert_subset (mem_sdiff.mp hi).1 (singleton_subset_iff.mpr (mem_sdiff.mp hj).1)
    have out {v : Point} (hv : v ∈ A) : v ∉ Z := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact (mem_sdiff.mp hi).2 hv
      obtain rfl := mem_singleton.mp h
      exact (mem_sdiff.mp hj).2 hv
    obtain ⟨V, vsub, vsize, poly, hit, proper⟩ := repairs Z zsub (card_pair ij)
      (out (by simp [A])) (out (by simp [A])) (out (by simp [A]))
    let W := V \ A
    have wv : W ⊆ V := sdiff_subset
    have wx : W ⊆ X := by
      intro z hz
      obtain ⟨m, n⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (vsub m)).1,n⟩
    have avoid {z : Point} (hz : z ∈ Z) : z ∉ W := fun h => (mem_sdiff.mp (vsub (wv h))).2 hz
    refine ⟨W, ?_, avoid (by simp [Z]), avoid (by simp [Z])⟩
    have nonempty : 0 < (V ∩ A).card := card_pos.mpr hit
    have lt : (V ∩ A).card < A.card := card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, by
      intro eq
      apply proper
      change A ⊆ V
      exact eq ▸ (inter_subset_left : V ∩ A ⊆ V)⟩
    have sum : W.card + (V ∩ A).card = V.card := card_sdiff_add_card_inter V A
    have atRoot (r : Point) (hr : r ∈ V ∩ A) : Anch r W :=
      fun x hx y hy z hz => poly r (mem_inter.mp hr).1 x (wv hx) y (wv hy) z (wv hz)
    by_cases one : (V ∩ A).card = 1
    · obtain ⟨r, hr⟩ := hit
      exact Or.inl ⟨wx, by omega, r, (mem_inter.mp hr).2, atRoot r hr⟩
    have count : 1 < (V ∩ A).card := by omega
    obtain ⟨r, hr, s, hs, ne⟩ := one_lt_card.mp count
    refine Or.inr ⟨wx, by omega, r, (mem_inter.mp hr).2, s, (mem_inter.mp hs).2, ne, atRoot r hr, ?_⟩
    intro x hx y hy
    have h := poly r (mem_inter.mp hr).1 s (mem_inter.mp hs).1 x (wv hx) y (wv hy)
    change 0 ≤ det r s x * det r s y * det r x y * det s x y at h
    rw [mul_assoc (det r s x * det r s y)] at h
    exact nonneg_of_mul_nonneg_right h (side r s (mem_inter.mp hr).2 (mem_inter.mp hs).2 ne x y (wx hx) (wx hy))
  have inside (W : Finset Point) (h : Single W ∨ Double W) : W ⊆ X := h.elim And.left And.left
  rcases repair_dichotomy X Single Double two inside repair with h | h
  · exact anchored_finish M gp (first T U a b c gp t33 u33 tri au bu cu ra rb rc h)
  · exact anchored_finish M gp (second T U a b c gp t33 u33 tri au bu cu ra rb rc h)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H1_R1
