import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-!
An integer grid criterion for the discrete Gram-matrix step of Erdős 661.
One fixed box size B must work at every denominator q. Coordinates are bounded
by Bq, squared labels by Bq², and every squared-distance residual by Bq.
The matching exception may vary at every denominator. Finite pigeonhole and
compactness give an exact separated planar configuration in the limit. The
converse below dilates the given point cloud and rounds at each denominator.
Thus the arithmetic condition loses no feasible Gram configurations.
-/

namespace OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1
open Filter Topology Finset Matrix

theorem constant_subsequence {F : Type} [Finite F] (lab : ℕ → F) :
    ∃ c : F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, lab (φ t) = c := by
  classical
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber lab
  have h : (Set.ofPred fun t => lab t = c).Infinite := Set.infinite_coe_iff.mp hc
  exact ⟨c, _, Nat.nth_strictMono h, Nat.nth_mem_of_infinite h⟩

theorem normalized_square (q : ℕ) (a b c d : ℤ) :
    ((a : ℝ) / q - (b : ℝ) / q)^2 + ((c : ℝ) / q - (d : ℝ) / q)^2 =
      (((a-b)^2 + (c-d)^2 : ℤ) : ℝ) / (q:ℝ)^2 := by
  push_cast
  ring

theorem decode_scale {I J : Type} (B q : ℕ) (hq : 0 < q)
    (p : I → Fin 2 → ℤ) (r : J → ℤ) (E : I → I → J → Prop)
    (box : ∀ i a, |p i a| ≤ (B:ℤ)*q) (pal : ∀ j, |r j| ≤ (B:ℤ)*q^2)
    (sep : ∀ i i', i ≠ i' → (q:ℤ)^2 ≤ (p i 0-p i' 0)^2 + (p i 1-p i' 1)^2)
    (fit : ∀ i i' j, E i i' j →
      |(p i 0-p i' 0)^2 + (p i 1-p i' 1)^2-r j| ≤ (B:ℤ)*q) :
    let u := fun i a => (p i a : ℝ)/q
    let s := fun j => (r j : ℝ)/(q:ℝ)^2
    (∀ i a, |u i a| ≤ B) ∧ (∀ j, |s j| ≤ B) ∧
    (∀ i i', i ≠ i' → 1 ≤ (u i 0-u i' 0)^2 + (u i 1-u i' 1)^2) ∧
    ∀ i i' j, E i i' j →
      |(u i 0-u i' 0)^2 + (u i 1-u i' 1)^2 - s j| ≤ (B:ℝ)/q := by
  dsimp only
  have pos : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨?_,?_,?_,?_⟩
  · intro i a
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact_mod_cast box i a
  · intro j
    rw [abs_div,abs_of_pos (sq_pos_of_pos pos),div_le_iff₀ (sq_pos_of_pos pos)]
    exact_mod_cast pal j
  · intro i i' h
    rw [normalized_square q,le_div_iff₀ (sq_pos_of_pos pos),one_mul]
    exact_mod_cast sep i i' h
  · intro i i' j h
    rw [normalized_square q,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos pos),
      div_le_div_iff₀ (sq_pos_of_pos pos) pos]
    have hf : |((((p i 0-p i' 0)^2 + (p i 1-p i' 1)^2 : ℤ) : ℝ) - (r j : ℝ))| ≤
        (B:ℝ)*q := by exact_mod_cast fit i i' j h
    nlinarith [mul_le_mul_of_nonneg_right hf pos.le]

/-- Compact recovery for a uniformly separated family with finitely many prescribed distance labels. -/
def H1 : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J]
    (B : ℝ) (E : I → I → J → Prop)
    (u : ℕ → I → Fin 2 → ℝ) (r : ℕ → J → ℝ) (δ : ℕ → ℝ)
    (_vanish : Tendsto δ atTop (𝓝 0))
    (_box : ∀ t i a, |u t i a| ≤ B) (_palette : ∀ t j, |r t j| ≤ B)
    (_sep : ∀ t i i', i ≠ i' →
      1 ≤ (u t i 0 - u t i' 0)^2 + (u t i 1 - u t i' 1)^2)
    (_fit : ∀ t i i' j, E i i' j →
      |(u t i 0 - u t i' 0)^2 + (u t i 1 - u t i' 1)^2 - r t j| ≤ δ t),
    ∃ (v : I → Fin 2 → ℝ) (s : J → ℝ),
      (∀ i i', i ≠ i' →
        1 ≤ (v i 0 - v i' 0)^2 + (v i 1 - v i' 1)^2) ∧
      ∀ i i' j, E i i' j → (v i 0 - v i' 0)^2 + (v i 1 - v i' 1)^2 = s j

/-- Integer feasibility at every grid denominator. Both the label assignment
and the uncovered edges may change when the grid is refined. Coordinates,
squared labels and their errors all have explicit finite bounds. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2*n)
    ∃ m B : ℕ, (k*m)^2 * (Nat.log 2 n + 1) ≤ n^2 ∧
      ∀ q : ℕ, 0 < q →
        ∃ (p : I ⊕ I → Fin 2 → ℤ) (r : Fin m → ℤ) (lab : I × I → Option (Fin m)),
          (∀ i a, |p i a| ≤ (B:ℤ)*q) ∧ (∀ j, |r j| ≤ (B:ℤ)*q^2) ∧
          (∀ i i', i ≠ i' → (q:ℤ)^2 ≤ (p i 0-p i' 0)^2 + (p i 1-p i' 1)^2) ∧
          (∀ i j l, lab (i,j) = some l →
            |(p (.inl i) 0-p (.inr j) 0)^2 + (p (.inl i) 1-p (.inr j) 1)^2-r l| ≤ (B:ℤ)*q) ∧
          ∀ M : Finset (I × I), Set.InjOn Prod.fst (M : Set (I × I)) →
            Set.InjOn Prod.snd (M : Set (I × I)) → (∀ e ∈ M, lab e = none) → M.card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R1_H1_R1.H2 := by
  classical
  intro compact grid k hk
  filter_upwards [grid k hk] with n hn
  obtain ⟨m,B,budget,feasible⟩ := hn
  let I := Fin (2*n)
  let V := I ⊕ I
  choose p r lab box pal sep fit matching using fun t : ℕ => feasible (t+1) (by omega)
  obtain ⟨c,φ,mono,fixed⟩ := constant_subsequence lab
  let E : V → V → Fin m → Prop := fun i j l =>
    ∃ a b : I, i = Sum.inl a ∧ j = Sum.inr b ∧ c (a,b) = some l
  let Q (t : ℕ) := φ t + 1
  let u (t : ℕ) (i : V) (a : Fin 2) := (p (φ t) i a : ℝ) / Q t
  let s (t : ℕ) (l : Fin m) := (r (φ t) l : ℝ) / (Q t : ℝ)^2
  have dec (t : ℕ) := decode_scale B (Q t) (by dsimp [Q]; omega)
    (p (φ t)) (r (φ t)) E (box _) (pal _) (sep _)
    (fun i j l h => by
      obtain ⟨a,b,rfl,rfl,hc⟩ := h
      exact fit _ a b l (by rw [fixed]; exact hc))
  have vanish : Tendsto (fun t => (B:ℝ)/(Q t:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (B:ℝ)).comp
      ((tendsto_add_atTop_nat 1).comp mono.tendsto_atTop)
  obtain ⟨v,d,apart,hit⟩ := compact V (Fin m) B E u s _ vanish
    (fun t => (dec t).1) (fun t => (dec t).2.1) (fun t => (dec t).2.2.1)
    (fun t => (dec t).2.2.2)
  let X : Matrix V (Fin 2) ℝ := v
  let G : Matrix V V ℝ := X * Xᵀ
  let D := Finset.univ.image d
  have cardD : D.card ≤ m := by simpa [D] using (Finset.card_image_le (f := d) (s := Finset.univ))
  have psd : G.PosSemidef := by
    simpa [G,Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose X
  have rank : G.rank ≤ 2 := calc
    G.rank ≤ X.rank := Matrix.rank_mul_le_left X Xᵀ
    _ = Module.finrank ℝ (LinearMap.range X.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_range_le X.mulVecLin
    _ = 2 := by simp
  have qeq (i j : V) : G i i + G j j - 2 * G i j =
      (v i 0-v j 0)^2 + (v i 1-v j 1)^2 := by
    have entry (a b : V) : G a b = v a 0*v b 0 + v a 1*v b 1 := by
      change (X * Xᵀ) a b = _
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      rfl
    rw [entry,entry,entry]
    ring
  refine ⟨G,D,psd,rank,le_trans ?_ budget,?_,?_⟩
  · gcongr
  · intro i j h
    exact lt_of_lt_of_le zero_lt_one ((apart i j h).trans (qeq i j).ge)
  · intro M hrow hcol hbad
    apply matching (φ 0) M hrow hcol
    intro e he
    rw [fixed]
    cases h : c e with
    | none => rfl
    | some l =>
      exfalso
      apply hbad e he
      exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,
        ((qeq (.inl e.1) (.inr e.2)).trans
          (hit _ _ l ⟨e.1,e.2,rfl,rfl,h⟩)).symm⟩


/-- Error for a single squared coordinate difference when both endpoints are
rounded down. It is linear in the grid denominator. -/
theorem round_axis (q C : ℕ) (hq : 0<q) (a b : ℝ) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    let X := (⌊(q:ℝ)*a⌋ : ℤ) - ⌊(q:ℝ)*b⌋
    |(X:ℝ)^2 - ((q:ℝ)*(a-b))^2| ≤ (4*(C:ℝ)+1)*q := by
  let u : ℝ := (⌊(q:ℝ)*a⌋ : ℤ)
  let v : ℝ := (⌊(q:ℝ)*b⌋ : ℤ)
  have eu := Int.floor_le ((q:ℝ)*a)
  have eu' := Int.lt_floor_add_one ((q:ℝ)*a)
  have ev := Int.floor_le ((q:ℝ)*b)
  have ev' := Int.lt_floor_add_one ((q:ℝ)*b)
  have err : |(u-v)-(q:ℝ)*(a-b)| ≤ 1 := by
    apply abs_le.mpr
    dsimp [u,v]
    constructor <;> linarith
  have sumDiff : |(u-v)+(q:ℝ)*(a-b)| ≤ (4*(C:ℝ)+1)*q := by
    have hbnd : |(q:ℝ)*(a-b)| ≤ (q:ℝ)*(2*C) := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (Nat.cast_nonneg _)
    have htri := abs_add_le ((u-v)-(q:ℝ)*(a-b)) (2*(q:ℝ)*(a-b))
    rw [show (u-v)-(q:ℝ)*(a-b)+2*(q:ℝ)*(a-b)=(u-v)+(q:ℝ)*(a-b) by ring,
      mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at htri
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    nlinarith
  dsimp only
  push_cast
  change |(u-v)^2-((q:ℝ)*(a-b))^2| ≤ _
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul_of_nonneg_left err (abs_nonneg _)).trans (by simpa using sumDiff)

theorem round_apart (q : ℕ) (hq : 0<q) (a b : ℝ) (hab : 3 ≤ |a-b|) :
    (q:ℤ)^2 ≤ (⌊(q:ℝ)*a⌋ - ⌊(q:ℝ)*b⌋)^2 := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have a0 := Int.floor_le ((q:ℝ)*a)
  have a1 := Int.lt_floor_add_one ((q:ℝ)*a)
  have b0 := Int.floor_le ((q:ℝ)*b)
  have b1 := Int.lt_floor_add_one ((q:ℝ)*b)
  rcases le_abs.mp hab with hp | hn
  · have h : (q:ℝ) ≤ (⌊(q:ℝ)*a⌋:ℝ) - (⌊(q:ℝ)*b⌋:ℝ) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q by positivity) (sub_nonneg.mpr hp)]
    exact_mod_cast pow_le_pow_left₀ (by positivity : (0:ℝ)≤q) h 2
  · have h : (q:ℝ) ≤ (⌊(q:ℝ)*b⌋:ℝ) - (⌊(q:ℝ)*a⌋:ℝ) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q by positivity) (sub_nonneg.mpr hn)]
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤q) h 2
    rw [sub_sq_comm] at hh
    exact_mod_cast hh
theorem floor_bound (x A : ℝ) (h : |x| ≤ A) : |(⌊x⌋ : ℝ)| ≤ A+1 := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  obtain ⟨l,r⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith

theorem quantize {I J : Type} (C : ℕ) (x : I → Fin 2 → ℝ) (s : J → ℝ)
    (E : I → I → J → Prop) (hb : ∀ i a, |x i a| ≤ C) (hr : ∀ j, |s j| ≤ C)
    (apart : ∀ i i', i ≠ i' → ∃ a, 3 ≤ |x i a - x i' a|)
    (good : ∀ i i' j, E i i' j → (x i 0-x i' 0)^2+(x i 1-x i' 1)^2=s j)
    (q : ℕ) (hq : 0<q) :
    let B : ℕ := 8*C+5
    ∃ (p : I → Fin 2 → ℤ) (r : J → ℤ),
      (∀ i a, |p i a| ≤ (B:ℤ)*q) ∧ (∀ j, |r j| ≤ (B:ℤ)*q^2) ∧
      (∀ i i', i ≠ i' → (q:ℤ)^2 ≤ (p i 0-p i' 0)^2+(p i 1-p i' 1)^2) ∧
      ∀ i i' j, E i i' j →
        |(p i 0-p i' 0)^2+(p i 1-p i' 1)^2-r j| ≤ (B:ℤ)*q := by
  dsimp only
  let p (i : I) (a : Fin 2) := ⌊(q:ℝ)*x i a⌋
  let r (j : J) := ⌊(q:ℝ)^2*s j⌋
  have q1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have cap (z t : ℝ) (hz : |z|≤C) (ht : 1≤t) :
      |(⌊t*z⌋ : ℝ)| ≤ (8*(C:ℝ)+5)*t := by
    have h0 : |t*z| ≤ t*C := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0≤t)]
      exact mul_le_mul_of_nonneg_left hz (by linarith)
    have h1 := floor_bound _ _ h0
    nlinarith [mul_nonneg (Nat.cast_nonneg C) (by linarith : 0≤t)]
  refine ⟨p,r,?_,?_,?_,?_⟩
  · intro i a
    exact_mod_cast cap (x i a) q (hb _ _) q1
  · intro j
    have hq2 : 1 ≤ (q:ℝ)^2 := one_le_pow₀ q1
    have bound := cap (s j) ((q:ℝ)^2) (hr _) hq2
    change |(r j : ℝ)| ≤ _ at bound
    exact_mod_cast bound
  · intro i i' h
    obtain ⟨a,ha⟩ := apart _ _ h
    have hh := round_apart q hq _ _ ha
    fin_cases a <;> dsimp [p] at * <;> nlinarith [sq_nonneg (p i 0-p i' 0),sq_nonneg (p i 1-p i' 1)]
  · intro i i' j h
    have haxis (a : Fin 2) :
        |((p i a-p i' a:ℤ):ℝ)^2 - ((q:ℝ)*(x i a-x i' a))^2| ≤ (4*(C:ℝ)+1)*q :=
      round_axis q C hq _ _ (hb i a) (hb i' a)
    have ha := abs_le.mp (haxis 0)
    have hb' := abs_le.mp (haxis 1)
    have he := good _ _ _ h
    have hr0 := Int.floor_le ((q:ℝ)^2*s j)
    have hr1 := Int.lt_floor_add_one ((q:ℝ)^2*s j)
    change (r j : ℝ) ≤ _ at hr0
    change _ < (r j : ℝ) + 1 at hr1
    have hh : |((p i 0-p i' 0:ℤ):ℝ)^2+((p i 1-p i' 1:ℤ):ℝ)^2-(r j:ℝ)| ≤ (8*(C:ℝ)+5)*q := by
      apply abs_le.mpr
      constructor <;> nlinarith [congrArg (fun b : ℝ => (q:ℝ)^2*b) he]
    exact_mod_cast hh

theorem uniform_scale {I : Type} [Fintype I] (x : I → Fin 2 → ℝ) (inj : Function.Injective x) :
    ∃ L : ℝ, 0 < L ∧ ∀ i j, i ≠ j → ∃ a, 3 ≤ |L*x i a-L*x j a| := by
  classical
  let w (i j : I) (a : Fin 2) := 3 / |x i a-x j a|
  have nn (i j : I) (a : Fin 2) : 0 ≤ w i j a := by dsimp [w]; positivity
  let L := 1+∑ i, ∑ j, ∑ a, w i j a
  have hp : 0<L := by dsimp [L]; positivity
  refine ⟨L,hp,?_⟩
  intro i j h
  obtain ⟨a,ha⟩ : ∃ a, x i a ≠ x j a := by
    by_contra! hh
    exact h (inj (funext hh))
  have h1 : w i j a ≤ ∑ b, w i j b :=
    single_le_sum (fun b _ => nn i j b) (mem_univ a)
  have h2 : (∑ b, w i j b) ≤ ∑ k, ∑ b, w i k b :=
    single_le_sum (f := fun k => ∑ b, w i k b) (fun _ _ => sum_nonneg fun _ _ => nn _ _ _) (mem_univ j)
  have h3 : (∑ k, ∑ b, w i k b) ≤ ∑ l, ∑ k, ∑ b, w l k b :=
    single_le_sum (f := fun l => ∑ k, ∑ b, w l k b) (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _) (mem_univ i)
  have hw : w i j a ≤ L := by dsimp only [L]; linarith
  refine ⟨a,?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ha))).mp hw

theorem uniform_bound {I J : Type} [Fintype I] [Fintype J]
    (x : I → Fin 2 → ℝ) (s : J → ℝ) :
    ∃ C : ℕ, (∀ i a, |x i a|≤C) ∧ ∀ j, |s j|≤C := by
  classical
  let A := ∑ i, ∑ a, |x i a|
  let B := ∑ j, |s j|
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C,hC⟩ := exists_nat_ge (A+B)
  refine ⟨C,?_,?_⟩
  · intro i a
    have h1 : |x i a| ≤ ∑ b, |x i b| := single_le_sum (f := fun b => |x i b|) (fun _ _ => abs_nonneg _) (mem_univ a)
    have h2 : (∑ b, |x i b|) ≤ A := single_le_sum (f := fun k => ∑ b, |x k b|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    linarith
  · intro j
    have h : |s j| ≤ B := single_le_sum (f := fun k => |s k|) (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith

-- Planar Gram realization from the accepted proof of Erdos661 R1.H2 by @ivillar.
open scoped MatrixOrder

/-- Padding a vector of length at most two to the plane preserves the sum of squares. -/
theorem pad_sum (d : ℕ) (hd : d ≤ 2) (f : Fin d → ℝ) :
    (∑ a : Fin 2, (if h : (a : ℕ) < d then f ⟨a, h⟩ else 0) ^ 2) = ∑ a : Fin d, f a ^ 2 := by
  interval_cases d <;> simp [Fin.sum_univ_succ]

/-- A real positive semidefinite matrix of rank at most two is the Gram matrix of planar
vectors, so its squared-distance table is realized in the plane. -/
theorem gram {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : G.PosSemidef)
    (hr : G.rank ≤ 2) :
    ∃ x : ι → EuclideanSpace ℝ (Fin 2), ∀ i j,
      dist (x i) (x j) ^ 2 = G i i + G j j - 2 * G i j := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  let L := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let b : ι → EuclideanSpace ℝ ι := fun i => L (B.col i)
  have hinner : ∀ i j, inner ℝ (b i) (b j) = G i j := by
    intro i j
    rw [hB]
    simp [b, L, Matrix.mul_apply, star_eq_conjTranspose, PiLp.inner_apply, Matrix.col, mul_comm]
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range b)
  have hW : Module.finrank ℝ W ≤ 2 := by
    have h1 : W = (Submodule.span ℝ (Set.range B.col)).map (L : (ι → ℝ) →ₗ[ℝ] _) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have h2 : Module.finrank ℝ W = B.rank := by
      rw [h1, LinearEquiv.finrank_map_eq, Matrix.rank_eq_finrank_span_cols]
    have h3 : G.rank = B.rank := by
      rw [hB, star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self]
    omega
  let e := stdOrthonormalBasis ℝ W
  have hbW : ∀ i, b i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let f : ι → Fin (Module.finrank ℝ W) → ℝ := fun i a => inner ℝ ((e a : W) : EuclideanSpace ℝ ι) (b i)
  let x : ι → EuclideanSpace ℝ (Fin 2) := fun i =>
    WithLp.toLp 2 (fun a => if h : (a : ℕ) < Module.finrank ℝ W then f i ⟨a, h⟩ else 0)
  refine ⟨x, fun i j => ?_⟩
  have hv : b i - b j ∈ W := W.sub_mem (hbW i) (hbW j)
  have hnorm : ‖b i - b j‖ ^ 2 = G i i + G j j - 2 * G i j := by
    rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner, hinner, hinner]
    ring
  have hpars : ∑ a, inner ℝ ((⟨b i - b j, hv⟩ : W)) (e a) ^ 2 = ‖b i - b j‖ ^ 2 := by
    rw [e.sum_sq_inner_left]
    rfl
  rw [← hnorm, ← hpars, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  have hcoord : ∀ a : Fin 2, dist (x i a) (x j a) ^ 2 =
      (if h : (a : ℕ) < Module.finrank ℝ W then
        inner ℝ ((⟨b i - b j, hv⟩ : W)) (e ⟨a, h⟩) else 0) ^ 2 := by
    intro a
    rw [Real.dist_eq, sq_abs]
    simp only [x, f]
    split_ifs with h
    · rw [← inner_sub_right, real_inner_comm, Submodule.coe_inner]
    · simp
  simp_rw [hcoord]
  exact pad_sum _ hW (fun a => inner ℝ (⟨b i - b j, hv⟩ : W) (e a))

/-- Rounding loses no configurations. Any allowable Gram matrix for the parent
step supplies integer witnesses at *every* denominator, in one fixed box. -/
theorem integer_grids_of_gram (h : OMA.R_Erdos661_erdos_661_R1_H1_R1.H2) : H2 := by
  classical
  intro k hk
  filter_upwards [h k hk] with n hn
  obtain ⟨G,D,psd,rank,budget,sep,matching⟩ := hn
  let I := Fin (2*n)
  let V := I ⊕ I
  obtain ⟨P,hP⟩ := gram G psd rank
  let x (i : V) (a : Fin 2) := P i a
  let Q (i j : V) := G i i + G j j - 2*G i j
  have coord (i j : V) : (x i 0-x j 0)^2+(x i 1-x j 1)^2 = Q i j := by
    dsimp only [Q]
    rw [← hP i j,EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_two]
    simp [x,Real.dist_eq]
  have inj : Function.Injective x := by
    intro i j he
    by_contra hij
    have eq := coord i j
    rw [he] at eq
    simp only [sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at eq
    exact (ne_of_gt (sep i j hij)) eq.symm
  obtain ⟨L,_,apart⟩ := uniform_scale x inj
  let d := (Fintype.equivFin D).symm
  let s (j : Fin (Fintype.card D)) := L^2*(d j : ℝ)
  let u (i : V) (a : Fin 2) := L*x i a
  let lab (e : I × I) : Option (Fin (Fintype.card D)) :=
    if hd : Q (.inl e.1) (.inr e.2) ∈ D then some (d.symm ⟨_,hd⟩) else none
  let E : V → V → Fin (Fintype.card D) → Prop := fun i j l =>
    ∃ a b : I, i = Sum.inl a ∧ j = Sum.inr b ∧ lab (a,b) = some l
  have exactFit (i j : V) (l) (hE : E i j l) :
      (u i 0-u j 0)^2+(u i 1-u j 1)^2 = s l := by
    obtain ⟨a,b,rfl,rfl,hl⟩ := hE
    dsimp only [lab] at hl
    split_ifs at hl with hd
    · obtain rfl := Option.some.inj hl
      simp only [s,Equiv.apply_symm_apply,u]
      have eq := coord (.inl a) (.inr b)
      linear_combination L^2 * eq
  obtain ⟨C,bu,bs⟩ := uniform_bound u s
  refine ⟨Fintype.card D,8*C+5,by simpa using budget,?_⟩
  intro q hq
  obtain ⟨p,r,bp,br,ap,hit⟩ := quantize C u s E bu bs apart exactFit q hq
  refine ⟨p,r,lab,bp,br,ap,?_,?_⟩
  · intro i j l hl
    exact hit _ _ _ ⟨i,j,rfl,rfl,hl⟩
  · intro M row col bad
    apply matching M row col
    intro e he hd
    have hl := bad e he
    simp [lab] at hl
    exact hl hd


end OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1
