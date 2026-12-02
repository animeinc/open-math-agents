import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1
import Mathlib

/-!
# Structural Reduction for the Two-Prime-Tail Odd Weird Target (`R2.H2.R1.H2`)

We establish unconditional structural constraints on all odd weird numbers and on every
witness of the two-prime-tail target `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2`,
and repackage the target as a lossless reduction eliminating the auxiliary parameters
`D, x, y` while embedding the newly proved invariants directly into `H2`:

1. **Unconditional `odd_weird_omega_ge_four`**: every odd weird number `n` has at least `4`
   distinct prime factors (`4 ≤ n.primeFactors.card`), proved by certifying that all eight
   primitive abundant 3-prime odd numbers (`945, 1575, 2205, 7425, 78975, 131625, 342225,
   570375`) are pseudoperfect via explicit 2- to 4-element excess divisor subsets.
2. **Sharp coprime prime-count bounds**: `3 ∤ n → 7 ≤ ω(n)` and `(3 ∤ n ∧ 5 ∤ n) → 15 ≤ ω(n)`
   for every odd abundant number `n`.
3. **Exact parity, coprimality, and gap obstructions** for two-prime-tail witnesses
   `n = m * p * q` with `σ(m) * (p + 1) * (q + 1) = 2 * m * p * q + E`:
   - `square_iff_odd_deficit`: `Odd (2 * m - σ(m)) ↔ IsSquare m`, and
     `¬ IsSquare m → 8 ∣ 2 * (m * p * q) + E`.
   - `two_prime_tail_coprime_sigma`: `¬ p ∣ σ(m) ∧ ¬ q ∣ σ(m) ∧ ¬ p ∣ (q + 1)`, plus
     `gcd (m * p * q) (σ (m * p * q)) ∣ E / 2`.
   - `two_prime_tail_gap_obstructions`: `∀ d ∈ m.divisors, d < E → 2 * d ≠ E → ¬ (E - d) ∣ m`,
     and in particular `E = 6 → ¬ 5 ∣ m ∧ (¬ 3 ∣ m → 13 ≤ m.primeFactors.card)`.
4. **Unconditional `two_prime_tail_omega_m_ge_three`**: every witness of `R2.H2.R1.H2`
   satisfies `3 ≤ m.primeFactors.card` (hence `5 ≤ (m * p * q).primeFactors.card`),
   eliminating every 4-prime two-prime-tail configuration across all excesses `E ≥ 2`.
5. **Lossless reduction (`two_prime_tail_criterion` and `main`)**: `H2 ↔ R2.H2.R1.H2`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R1

open ArithmeticFunction

/- ### Part 1: Basic `sigma`, monotonicity, and pseudoperfect helpers -/

private theorem sigma_prime_factor_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  have fac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← fac]
  refine IsMultiplicative.map_prod _ isMultiplicative_sigma _ ?_
  intro p hp q hq distinct
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr distinct).pow _ _

private theorem sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  rw [pow_succ] at hgeo
  omega

private theorem sigma_dvd_mul_le (d k : ℕ) (hdk : 0 < d * k) :
    k * sigma 1 d ≤ sigma 1 (d * k) := by
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hdk
  rw [sigma_one_apply, sigma_one_apply, Finset.mul_sum]
  have hinj : Function.Injective (fun x : ℕ => k * x) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hk0 h
  have hsub : d.divisors.image (fun x => k * x) ⊆ (d * k).divisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, hdk.ne'⟩
    rcases (Nat.mem_divisors.mp hx).1 with ⟨c, rfl⟩
    exact ⟨c, by ring⟩
  calc
    ∑ x ∈ d.divisors, k * x = ∑ y ∈ d.divisors.image (fun x => k * x), y :=
      (Finset.sum_image (f := fun x => x) (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ y ∈ (d * k).divisors, y := Finset.sum_le_sum_of_subset hsub

/-- Monotonicity of excess under divisibility: if `d ∣ n` and `d` is abundant (or perfect),
then the excess `σ(n) - 2*n` is at least `σ(d) - 2*d`. -/
theorem excess_mono_of_dvd {d n : ℕ} (hdvd : d ∣ n) (hn : 0 < n) (hab : 2 * d ≤ sigma 1 d) :
    sigma 1 d - 2 * d ≤ sigma 1 n - 2 * n := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left hn
  have hle := sigma_dvd_mul_le d k hn
  have hmul : k * (sigma 1 d - 2 * d) ≤ sigma 1 (d * k) - 2 * (d * k) := by
    have : k * sigma 1 d = k * (sigma 1 d - 2 * d) + 2 * (d * k) := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : k * (2 * d) ≤ k * sigma 1 d := Nat.mul_le_mul_left k hab
      have h2 : k * (2 * d) = 2 * (d * k) := by ring
      omega
    omega
  have h1 : sigma 1 d - 2 * d ≤ k * (sigma 1 d - 2 * d) :=
    Nat.le_mul_of_pos_left _ hk
  omega

/-- Any positive multiple of a pseudoperfect number is pseudoperfect. -/
theorem pseudoperfect_mul_of_dvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hpp : d.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, S, hS_sub, hS_sum⟩ := hpp
  refine ⟨hn, S.image (fun x => k * x), ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx_prop := Nat.mem_properDivisors.mp (hS_sub hx)
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rcases hx_prop.1 with ⟨c, rfl⟩
      exact ⟨c, by ring⟩
    · calc
        k * x < k * d := Nat.mul_lt_mul_of_pos_left hx_prop.2 hk
        _ = d * k := mul_comm k d
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h), ← Finset.mul_sum,
      hS_sum, mul_comm]

private theorem sum_properDivisors_add_self_eq_sigma {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, d) + n = sigma 1 n := by
  have hins : insert n n.properDivisors = n.divisors := by
    ext d
    simp only [Finset.mem_insert, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro (rfl | ⟨hd, _⟩)
      · exact ⟨dvd_rfl, hn.ne'⟩
      · exact ⟨hd, hn.ne'⟩
    · rintro ⟨hd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hn hd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hlt⟩
  have hnot : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← hins, Finset.sum_insert hnot, add_comm]

/-- A positive integer `n` is pseudoperfect whenever a subset `T` of its proper divisors
sums to the excess `σ(n) - 2*n`. -/
theorem pseudoperfect_of_excess_subset {n : ℕ} {T : Finset ℕ} (hn : 0 < n)
    (hT : T ⊆ n.properDivisors) (hsum : (∑ d ∈ T, d) + 2 * n = sigma 1 n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff (f := fun x => x) hT
  have htot := sum_properDivisors_add_self_eq_sigma hn
  omega

private theorem sigma_three_pow_mul {p q r a b c : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    sigma 1 (p ^ a * q ^ b * r ^ c) = sigma 1 (p ^ a) * sigma 1 (q ^ b) * sigma 1 (r ^ c) := by
  have h1 : (p ^ a).Coprime (q ^ b) := (hpq.pow_left a).pow_right b
  have h2 : (p ^ a * q ^ b).Coprime (r ^ c) :=
    ((hpr.pow_left a).mul_left (hqr.pow_left b)).pow_right c
  rw [isMultiplicative_sigma.map_mul_of_coprime h2,
      isMultiplicative_sigma.map_mul_of_coprime h1]

private theorem sigma_four_pow_mul {p q r s a b c d : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hps : p.Coprime s)
    (hqr : q.Coprime r) (hqs : q.Coprime s) (hrs : r.Coprime s) :
    sigma 1 (p ^ a * q ^ b * r ^ c * s ^ d) =
      sigma 1 (p ^ a) * sigma 1 (q ^ b) * sigma 1 (r ^ c) * sigma 1 (s ^ d) := by
  have h3 : (p ^ a * q ^ b * r ^ c).Coprime (s ^ d) :=
    (((hps.pow_left a).mul_left (hqs.pow_left b)).mul_left (hrs.pow_left c)).pow_right d
  rw [isMultiplicative_sigma.map_mul_of_coprime h3, sigma_three_pow_mul hpq hpr hqr]

private theorem sigma_pp_val {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i :=
  sigma_one_apply_prime_pow hp

/- ### Part 2: All eight primitive abundant 3-prime odd numbers are pseudoperfect,
and `odd_weird_omega_ge_four` -/

private theorem sigma_945 : sigma 1 945 = 1920 := by
  rw [show (945 : ℕ) = 3 ^ 3 * 5 ^ 1 * 7 ^ 1 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_1575 : sigma 1 1575 = 3224 := by
  rw [show (1575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 1 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_2205 : sigma 1 2205 = 4446 := by
  rw [show (2205 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 2 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_7425 : sigma 1 7425 = 14880 := by
  rw [show (7425 : ℕ) = 3 ^ 3 * 5 ^ 2 * 11 ^ 1 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_78975 : sigma 1 78975 = 157976 := by
  rw [show (78975 : ℕ) = 3 ^ 5 * 5 ^ 2 * 13 ^ 1 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_131625 : sigma 1 131625 = 264264 := by
  rw [show (131625 : ℕ) = 3 ^ 4 * 5 ^ 3 * 13 ^ 1 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_342225 : sigma 1 342225 = 686433 := by
  rw [show (342225 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 ^ 2 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem sigma_570375 : sigma 1 570375 = 1141920 := by
  rw [show (570375 : ℕ) = 3 ^ 3 * 5 ^ 3 * 13 ^ 2 by decide,
      sigma_three_pow_mul (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide)]
  decide

private theorem pseudoperfect_945 : (945 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {9, 21}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_945]; decide

private theorem pseudoperfect_1575 : (1575 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {3, 15, 21, 35}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_1575]; decide

private theorem pseudoperfect_2205 : (2205 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {15, 21}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_2205]; decide

private theorem pseudoperfect_7425 : (7425 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {5, 25}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_7425]; decide

private theorem pseudoperfect_78975 : (78975 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {1, 25}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_78975]; decide

private theorem pseudoperfect_131625 : (131625 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {39, 975}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_131625]; decide

private theorem pseudoperfect_342225 : (342225 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {3, 225, 1755}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_342225]; decide

private theorem pseudoperfect_570375 : (570375 : ℕ).Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (T := {325, 845}) (by decide) ?_ ?_
  · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  · rw [sigma_570375]; decide

private theorem euler_prod_le {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [sigma_prime_factor_product hn]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun p hp =>
    (sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) _).le

private theorem euler_prod_strict {n : ℕ} (hn : 1 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) := by
  have hn0 : n ≠ 0 := by omega
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [sigma_prime_factor_product hn0]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  exact Finset.prod_lt_prod_of_nonempty (fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < sigma 1 (p ^ n.factorization p) := by
        rw [sigma_one_apply_prime_pow hp']
        exact Finset.sum_pos (fun i _ => pow_pos hp'.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact Nat.mul_pos hpos (by have := hp'.two_le; omega))
    (fun p hp => sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) _) hne

private theorem prime_ge_three_of_odd {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpo := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)
  have h2 := hpp.two_le
  obtain ⟨k, hk⟩ := hpo
  omega

private theorem pow_dvd_three_prod {p0 p1 p2 a0 a1 a2 b0 b1 b2 : ℕ}
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    p0 ^ b0 * p1 ^ b1 * p2 ^ b2 ∣ p0 ^ a0 * p1 ^ a1 * p2 ^ a2 :=
  mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow p0 h0) (Nat.pow_dvd_pow p1 h1)) (Nat.pow_dvd_pow p2 h2)

private theorem pow_dvd_four_prod {p0 p1 p2 p3 a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3) :
    p0 ^ b0 * p1 ^ b1 * p2 ^ b2 * p3 ^ b3 ∣ p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
  mul_dvd_mul (pow_dvd_three_prod h0 h1 h2) (Nat.pow_dvd_pow p3 h3)

private theorem extract_two_primes {n : ℕ} (hn : n ≠ 0) (hc : n.primeFactors.card = 2) :
    ∃ p0 p1 a0 a1 : ℕ,
      p0.Prime ∧ p1.Prime ∧ p0 < p1 ∧ 1 ≤ a0 ∧ 1 ≤ a1 ∧
      n.primeFactors = {p0, p1} ∧ n = p0 ^ a0 * p1 ^ a1 := by
  obtain ⟨x, y, hxy, hpf⟩ := Finset.card_eq_two.mp hc
  have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hex : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y, n.factorization x, n.factorization y, hx, hy, hlt,
      hex x (by rw [hpf]; simp), hex y (by rw [hpf]; simp), hpf, ?_⟩
    conv_lhs => rw [← hfac]
    rw [hpf, Finset.prod_pair hlt.ne]
  · have hpf' : n.primeFactors = {y, x} := by rw [hpf]; ext z; simp [or_comm]
    refine ⟨y, x, n.factorization y, n.factorization x, hy, hx, hgt,
      hex y (by rw [hpf']; simp), hex x (by rw [hpf']; simp), hpf', ?_⟩
    conv_lhs => rw [← hfac]
    rw [hpf', Finset.prod_pair hgt.ne]

private theorem extract_three_primes {n : ℕ} (hn : n ≠ 0) (hc : n.primeFactors.card = 3) :
    ∃ p0 p1 p2 a0 a1 a2 : ℕ,
      p0.Prime ∧ p1.Prime ∧ p2.Prime ∧ p0 < p1 ∧ p1 < p2 ∧
      1 ≤ a0 ∧ 1 ≤ a1 ∧ 1 ≤ a2 ∧
      n.primeFactors = {p0, p1, p2} ∧ n = p0 ^ a0 * p1 ^ a1 * p2 ^ a2 := by
  let l := n.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 3 := by rw [Finset.length_sort, hc]
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hst : l.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  rcases List.length_eq_three.mp hlen with ⟨p0, p1, p2, hl⟩
  rw [hl] at hnd hst
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hst).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have hpf : n.primeFactors = {p0, p1, p2} := by
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    change x ∈ l ↔ _
    rw [hl]
    simp
  have hp0 : p0.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hex : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  refine ⟨p0, p1, p2, n.factorization p0, n.factorization p1, n.factorization p2,
    hp0, hp1, hp2, h01, h12, hex p0 (by rw [hpf]; simp), hex p1 (by rw [hpf]; simp),
    hex p2 (by rw [hpf]; simp), hpf, ?_⟩
  conv_lhs => rw [← hfac]
  rw [hpf, Finset.prod_insert (by simp; omega), Finset.prod_pair h12.ne]
  ring

private theorem odd_abundant_omega_ge_three {n : ℕ} (hn : Odd n) (hab : 2 * n < sigma 1 n) :
    3 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hn1 : 1 < n := by
    by_contra! hle
    have : n = 1 := by omega
    subst this; simp at hab
  by_contra! hlt
  have hlt_eul := euler_prod_strict hn1
  have h2lt : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have hmul : 2 * n * (∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) :=
      lt_trans (Nat.mul_lt_mul_of_pos_right hab hpos) hlt_eul
    have hmul' : n * (2 * (∏ p ∈ n.primeFactors, (p - 1))) < n * (∏ p ∈ n.primeFactors, p) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul'
  interval_cases hc : n.primeFactors.card
  · exact (Nat.nonempty_primeFactors.mpr hn1).ne_empty (Finset.card_eq_zero.mp hc)
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hc
    have hp3 : 3 ≤ p := prime_ge_three_of_odd hn (by rw [hpf]; simp)
    rw [hpf] at h2lt; simp at h2lt; omega
  · obtain ⟨p0, p1, _, _, hp0, hp1, h01, _, _, hpf, _⟩ := extract_two_primes hn0 hc
    have hp0_ge : 3 ≤ p0 := prime_ge_three_of_odd hn (by rw [hpf]; simp)
    have hp1_ge : 5 ≤ p1 := by
      have hpo : Odd p1 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      obtain ⟨k, hk⟩ := hpo; omega
    rw [hpf, Finset.prod_pair h01.ne, Finset.prod_pair h01.ne] at h2lt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp0_ge
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hp1_ge
    have hsub : 2 * ((3 + u - 1) * (5 + v - 1)) = 2 * ((2 + u) * (4 + v)) := by
      rw [show 3 + u - 1 = 2 + u by omega, show 5 + v - 1 = 4 + v by omega]
    rw [hsub] at h2lt
    nlinarith

/-- **Unconditional theorem for all odd weird numbers**: every odd weird number has at least
`4` distinct prime factors (`4 ≤ n.primeFactors.card`). -/
theorem odd_weird_omega_ge_four {n : ℕ} (hn : Odd n) (hw : n.Weird) :
    4 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  have hge3 := odd_abundant_omega_ge_three hn hab
  by_contra! hlt4
  have hc3 : n.primeFactors.card = 3 := by omega
  obtain ⟨p0, p1, p2, a0, a1, a2, hp0, hp1, hp2, h01, h12, ha0, ha1, ha2, hpf, hn_eq⟩ :=
    extract_three_primes hn0 hc3
  have hn1 : 1 < n := by
    have : 1 < p0 ^ a0 := Nat.one_lt_pow (by omega) hp0.one_lt
    have h1 : 1 ≤ p1 ^ a1 := Nat.one_le_pow _ _ hp1.pos
    have h2 : 1 ≤ p2 ^ a2 := Nat.one_le_pow _ _ hp2.pos
    have h12 : 1 ≤ p1 ^ a1 * p2 ^ a2 := Nat.mul_pos h1 h2
    rw [hn_eq, mul_assoc]; nlinarith
  have h2lt : 2 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) < p0 * p1 * p2 := by
    have hlt_eul := euler_prod_strict hn1
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have hmul : n * (2 * (∏ p ∈ n.primeFactors, (p - 1))) < n * (∏ p ∈ n.primeFactors, p) := by
      have := lt_trans (Nat.mul_lt_mul_of_pos_right hab hpos) hlt_eul; linarith
    have hbase := Nat.lt_of_mul_lt_mul_left hmul
    rw [hpf, Finset.prod_insert (by simp; omega), Finset.prod_pair h12.ne,
        Finset.prod_insert (by simp; omega), Finset.prod_pair h12.ne] at hbase
    linarith
  have hp0_ge : 3 ≤ p0 := prime_ge_three_of_odd hn (by rw [hpf]; simp)
  have hp0_eq : p0 = 3 := by
    by_contra hne
    have h5 : 5 ≤ p0 := by
      have hpo : Odd p0 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      obtain ⟨k, hk⟩ := hpo; omega
    have h7 : 7 ≤ p1 := by
      have hpo : Odd p1 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      obtain ⟨k, hk⟩ := hpo; omega
    have h11 : 11 ≤ p2 := by
      have hpo : Odd p2 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      have h9 : p2 ≠ 9 := fun h => by subst h; exact absurd hp2 (by decide)
      obtain ⟨k, hk⟩ := hpo; omega
    have m0 : 4 * p0 ≤ 5 * (p0 - 1) := by omega
    have m1 : 6 * p1 ≤ 7 * (p1 - 1) := by omega
    have m2 : 10 * p2 ≤ 11 * (p2 - 1) := by omega
    have hprod : (4 * p0) * (6 * p1) * (10 * p2) ≤
        (5 * (p0 - 1)) * (7 * (p1 - 1)) * (11 * (p2 - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul m0 m1) m2
    have h1 : 240 * (p0 * p1 * p2) ≤ 385 * ((p0 - 1) * (p1 - 1) * (p2 - 1)) := by linarith
    have hpos3 : 0 < p0 * p1 * p2 := by positivity
    omega
  subst hp0_eq
  have hp1_eq : p1 = 5 := by
    by_contra hne
    have h7 : 7 ≤ p1 := by
      have hpo : Odd p1 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      obtain ⟨k, hk⟩ := hpo; omega
    have h11 : 11 ≤ p2 := by
      have hpo : Odd p2 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      have h9 : p2 ≠ 9 := fun h => by subst h; exact absurd hp2 (by decide)
      obtain ⟨k, hk⟩ := hpo; omega
    have m1 : 6 * p1 ≤ 7 * (p1 - 1) := by omega
    have m2 : 10 * p2 ≤ 11 * (p2 - 1) := by omega
    have hprod : (6 * p1) * (10 * p2) ≤ (7 * (p1 - 1)) * (11 * (p2 - 1)) := Nat.mul_le_mul m1 m2
    have h1 : 60 * (p1 * p2) ≤ 77 * ((p1 - 1) * (p2 - 1)) := by linarith
    have h2 : 4 * ((p1 - 1) * (p2 - 1)) < 3 * (p1 * p2) := by linarith
    omega
  subst hp1_eq
  have hp2_lt : p2 < 16 := by omega
  have hp2_cases : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
    interval_cases p2
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp2 (by decide)
  have hsig_split : sigma 1 n = sigma 1 (3 ^ a0) * sigma 1 (5 ^ a1) * sigma 1 (p2 ^ a2) := by
    rw [hn_eq]
    exact sigma_three_pow_mul (by decide) ((Nat.coprime_primes (by decide) hp2).mpr (by omega))
      ((Nat.coprime_primes (by decide) hp2).mpr (by omega))
  have hb3 := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 3) a0
  have hb5 := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) a1
  have hbp := sigma_prime_pow_mul_pred_lt hp2 a2
  rcases hp2_cases with rfl | rfl | rfl
  · -- p2 = 7
    by_cases h3 : 3 ≤ a0
    · have hd : 945 ∣ n := by
        rw [hn_eq, show (945 : ℕ) = 3 ^ 3 * 5 ^ 1 * 7 ^ 1 by decide]
        exact pow_dvd_three_prod h3 ha1 ha2
      exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_945)
    · by_cases h1 : a0 = 1
      · subst h1
        have hs3 : sigma 1 (3 ^ 1) = 4 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_split, hs3] at hab
        have hmul : (sigma 1 (5 ^ a1) * 4) * (sigma 1 (7 ^ a2) * 6) < (5 ^ a1 * 5) * (7 ^ a2 * 7) :=
          Nat.mul_lt_mul'' hb5 hbp
        have h1 : 2 * n * 24 = 144 * (5 ^ a1 * 7 ^ a2) := by rw [hn_eq]; ring
        have h2 : 4 * sigma 1 (5 ^ a1) * sigma 1 (7 ^ a2) * 24 < 140 * (5 ^ a1 * 7 ^ a2) := by linarith
        omega
      · have ha0_2 : a0 = 2 := by omega
        subst ha0_2
        by_cases h5 : 2 ≤ a1
        · have hd : 1575 ∣ n := by
            rw [hn_eq, show (1575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 1 by decide]
            exact pow_dvd_three_prod le_rfl h5 ha2
          exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_1575)
        · by_cases h7 : 2 ≤ a2
          · have hd : 2205 ∣ n := by
              rw [hn_eq, show (2205 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 2 by decide]
              exact pow_dvd_three_prod le_rfl ha1 h7
            exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_2205)
          · have ha1_1 : a1 = 1 := by omega
            have ha2_1 : a2 = 1 := by omega
            subst ha1_1; subst ha2_1
            rw [hsig_split, sigma_pp_val (by decide), sigma_pp_val (by decide),
                sigma_pp_val (by decide), hn_eq] at hab
            norm_num at hab
  · -- p2 = 11
    by_cases h3 : a0 ≤ 2
    · have hs3_le : 9 * sigma 1 (3 ^ a0) ≤ 13 * 3 ^ a0 := by
        interval_cases a0 <;> (rw [sigma_pp_val (by decide)]; decide)
      have hmul : (sigma 1 (5 ^ a1) * 4) * (sigma 1 (11 ^ a2) * 10) <
          (5 ^ a1 * 5) * (11 ^ a2 * 11) :=
        Nat.mul_lt_mul'' hb5 hbp
      have htot : (9 * sigma 1 (3 ^ a0)) * (sigma 1 (5 ^ a1) * 4 * (sigma 1 (11 ^ a2) * 10)) <
          (13 * 3 ^ a0) * (5 ^ a1 * 5 * (11 ^ a2 * 11)) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hs3_le) (Nat.mul_lt_mul_of_pos_left hmul (by positivity))
      rw [hsig_split, hn_eq] at hab
      have h1 : 360 * (sigma 1 (3 ^ a0) * sigma 1 (5 ^ a1) * sigma 1 (11 ^ a2)) <
          715 * (3 ^ a0 * 5 ^ a1 * 11 ^ a2) := by linarith
      omega
    · by_cases h5 : a1 = 1
      · subst h5
        have hs5 : sigma 1 (5 ^ 1) = 6 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_split, hs5, hn_eq] at hab
        have hmul : (sigma 1 (3 ^ a0) * 2) * (sigma 1 (11 ^ a2) * 10) <
            (3 ^ a0 * 3) * (11 ^ a2 * 11) :=
          Nat.mul_lt_mul'' hb3 hbp
        have h1 : 20 * (sigma 1 (3 ^ a0) * 6 * sigma 1 (11 ^ a2)) <
            198 * (3 ^ a0 * 11 ^ a2) := by linarith
        have h2 : 20 * (2 * (3 ^ a0 * 5 ^ 1 * 11 ^ a2)) = 200 * (3 ^ a0 * 11 ^ a2) := by ring
        omega
      · have hd : 7425 ∣ n := by
          rw [hn_eq, show (7425 : ℕ) = 3 ^ 3 * 5 ^ 2 * 11 ^ 1 by decide]
          exact pow_dvd_three_prod (by omega) (by omega) ha2
        exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_7425)
  · -- p2 = 13
    by_cases h3 : a0 ≤ 2
    · have hs3_le : 9 * sigma 1 (3 ^ a0) ≤ 13 * 3 ^ a0 := by
        interval_cases a0 <;> (rw [sigma_pp_val (by decide)]; decide)
      have hmul : (sigma 1 (5 ^ a1) * 4) * (sigma 1 (13 ^ a2) * 12) <
          (5 ^ a1 * 5) * (13 ^ a2 * 13) :=
        Nat.mul_lt_mul'' hb5 hbp
      have htot : (9 * sigma 1 (3 ^ a0)) * (sigma 1 (5 ^ a1) * 4 * (sigma 1 (13 ^ a2) * 12)) <
          (13 * 3 ^ a0) * (5 ^ a1 * 5 * (13 ^ a2 * 13)) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hs3_le) (Nat.mul_lt_mul_of_pos_left hmul (by positivity))
      rw [hsig_split, hn_eq] at hab
      have h1 : 432 * (sigma 1 (3 ^ a0) * sigma 1 (5 ^ a1) * sigma 1 (13 ^ a2)) <
          845 * (3 ^ a0 * 5 ^ a1 * 13 ^ a2) := by linarith
      omega
    · by_cases h5 : a1 = 1
      · subst h5
        have hs5 : sigma 1 (5 ^ 1) = 6 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_split, hs5, hn_eq] at hab
        have hmul : (sigma 1 (3 ^ a0) * 2) * (sigma 1 (13 ^ a2) * 12) <
            (3 ^ a0 * 3) * (13 ^ a2 * 13) :=
          Nat.mul_lt_mul'' hb3 hbp
        have h1 : 24 * (sigma 1 (3 ^ a0) * 6 * sigma 1 (13 ^ a2)) <
            234 * (3 ^ a0 * 13 ^ a2) := by linarith
        have h2 : 24 * (2 * (3 ^ a0 * 5 ^ 1 * 13 ^ a2)) = 240 * (3 ^ a0 * 13 ^ a2) := by ring
        omega
      · by_cases h35 : 5 ≤ a0
        · have hd : 78975 ∣ n := by
            rw [hn_eq, show (78975 : ℕ) = 3 ^ 5 * 5 ^ 2 * 13 ^ 1 by decide]
            exact pow_dvd_three_prod h35 (by omega) ha2
          exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_78975)
        · by_cases h34 : a0 = 4
          · subst h34
            by_cases h53 : 3 ≤ a1
            · have hd : 131625 ∣ n := by
                rw [hn_eq, show (131625 : ℕ) = 3 ^ 4 * 5 ^ 3 * 13 ^ 1 by decide]
                exact pow_dvd_three_prod le_rfl h53 ha2
              exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_131625)
            · have ha1_2 : a1 = 2 := by omega
              subst ha1_2
              by_cases h13_2 : 2 ≤ a2
              · have hd : 342225 ∣ n := by
                  rw [hn_eq, show (342225 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 ^ 2 by decide]
                  exact pow_dvd_three_prod le_rfl le_rfl h13_2
                exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_342225)
              · have ha2_1 : a2 = 1 := by omega
                subst ha2_1
                rw [hsig_split, sigma_pp_val (by decide), sigma_pp_val (by decide),
                    sigma_pp_val (by decide), hn_eq] at hab
                norm_num at hab
          · have ha0_3 : a0 = 3 := by omega
            subst ha0_3
            have hs3 : sigma 1 (3 ^ 3) = 40 := by rw [sigma_pp_val (by decide)]; decide
            by_cases h52 : a1 = 2
            · subst h52
              have hs5 : sigma 1 (5 ^ 2) = 31 := by rw [sigma_pp_val (by decide)]; decide
              rw [hsig_split, hs3, hs5, hn_eq] at hab
              have h1 : 12 * (40 * 31 * sigma 1 (13 ^ a2)) < 16120 * 13 ^ a2 := by linarith
              have h2 : 12 * (2 * (3 ^ 3 * 5 ^ 2 * 13 ^ a2)) = 16200 * 13 ^ a2 := by ring
              omega
            · by_cases h13_1 : a2 = 1
              · subst h13_1
                have hs13 : sigma 1 (13 ^ 1) = 14 := by rw [sigma_pp_val (by decide)]; decide
                rw [hsig_split, hs3, hs13, hn_eq] at hab
                have h1 : 4 * (40 * sigma 1 (5 ^ a1) * 14) < 2800 * 5 ^ a1 := by linarith
                have h2 : 4 * (2 * (3 ^ 3 * 5 ^ a1 * 13 ^ 1)) = 2808 * 5 ^ a1 := by ring
                omega
              · have hd : 570375 ∣ n := by
                  rw [hn_eq, show (570375 : ℕ) = 3 ^ 3 * 5 ^ 3 * 13 ^ 2 by decide]
                  exact pow_dvd_three_prod le_rfl (by omega) (by omega)
                exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hd pseudoperfect_570375)

/- ### Part 3: Sharp coprime Euler prime-count lower bounds -/

private theorem ratio_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have : a * (b - 1) + a = a * b := by
    calc a * (b - 1) + a = a * (b - 1 + 1) := by ring
      _ = a * b := by rw [Nat.sub_add_cancel (by omega)]
  have : b * (a - 1) + b = a * b := by
    calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
      _ = a * b := mul_comm b a
  omega

private theorem list_prod_ratio_le : ∀ (ps ms : List ℕ) (hlen : ps.length = ms.length),
    (∀ i (hi : i < ms.length), 2 ≤ ms[i] ∧ ms[i] ≤ ps[i]'(by omega)) →
    ps.prod * (ms.map (· - 1)).prod ≤ ms.prod * (ps.map (· - 1)).prod
  | [], [], _, _ => by simp
  | p :: ps, m :: ms, hlen, hdom => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 := hdom 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hhead : p * (m - 1) ≤ m * (p - 1) := ratio_le_of_le h0.1 h0.2
    have htail : ps.prod * (ms.map (· - 1)).prod ≤ ms.prod * (ps.map (· - 1)).prod :=
      list_prod_ratio_le ps ms hlen (fun i hi => by
        simpa using hdom (i + 1) (Nat.succ_lt_succ hi))
    simp only [List.map_cons, List.prod_cons]
    calc
      (p * ps.prod) * ((m - 1) * (ms.map (· - 1)).prod)
          = (p * (m - 1)) * (ps.prod * (ms.map (· - 1)).prod) := by ring
      _ ≤ (m * (p - 1)) * (ms.prod * (ps.map (· - 1)).prod) := Nat.mul_le_mul hhead htail
      _ = (m * ms.prod) * ((p - 1) * (ps.map (· - 1)).prod) := by ring

private theorem take_ratio_le : ∀ (ms : List ℕ) (k : ℕ),
    (∀ x ∈ ms, 2 ≤ x) → k ≤ ms.length →
    (ms.take k).prod * (ms.map (· - 1)).prod ≤ ms.prod * ((ms.take k).map (· - 1)).prod
  | [], k, _, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | m :: ms, 0, hm, _ => by
    simp only [List.take_zero, List.map_nil, List.prod_nil, one_mul, mul_one]
    have hsub : ∀ l : List ℕ, (l.map (· - 1)).prod ≤ l.prod := fun l => by
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul (Nat.sub_le a 1) ih
    exact hsub (m :: ms)
  | m :: ms, k + 1, hm, hk => by
    simp only [List.length_cons] at hk
    have ih := take_ratio_le ms k (fun x hx => hm x (by simp [hx])) (by omega)
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    have hm1 : m - 1 ≤ m := Nat.sub_le m 1
    calc
      (m * (ms.take k).prod) * ((m - 1) * (ms.map (· - 1)).prod)
          = (m * (m - 1)) * ((ms.take k).prod * (ms.map (· - 1)).prod) := by ring
      _ ≤ (m * (m - 1)) * (ms.prod * ((ms.take k).map (· - 1)).prod) :=
        Nat.mul_le_mul_left _ ih
      _ = (m * ms.prod) * ((m - 1) * ((ms.take k).map (· - 1)).prod) := by ring

private theorem getLastD_eq_getElem : ∀ (l : List ℕ) (hl : l ≠ []),
    l.getLastD 0 = l[l.length - 1]'(by cases l with | nil => exact absurd rfl hl | cons _ _ => simp)
  | [], hl => absurd rfl hl
  | [a], _ => rfl
  | _ :: b :: bs, _ => by
    simpa [List.getLastD] using getLastD_eq_getElem (b :: bs) (by simp)

private theorem sorted_primes_dominate {M : ℕ} {ps ms : List ℕ}
    (hps_prime : ∀ p ∈ ps, p.Prime ∧ p.Coprime M)
    (hps_sorted : ps.Pairwise (· < ·))
    (hms_sorted : ms.Pairwise (· < ·))
    (hms_complete : ∀ x, x < ms.getLastD 0 → x.Prime → x.Coprime M → x ∈ ms)
    (hlen : ps.length ≤ ms.length) :
    ∀ i (hi : i < ps.length), ms[i]'(by omega) ≤ ps[i] := by
  intro i hi
  have hne : ms ≠ [] := by
    intro h; subst h; simp only [List.length_nil] at hlen; omega
  have hlast_eq : ms.getLastD 0 = ms[ms.length - 1]'(by cases ms with | nil => exact absurd rfl hne | cons _ _ => simp) :=
    getLastD_eq_getElem ms hne
  induction i with
  | zero =>
    by_contra! hlt
    have hlast : ps[0] < ms.getLastD 0 := by
      rw [hlast_eq]
      rcases eq_or_lt_of_le (show 0 ≤ ms.length - 1 by omega) with heq | hlt_idx
      · have hsame : ms[ms.length - 1]'(by omega) = ms[0]'(by omega) := by congr 1; omega
        omega
      · have := (List.pairwise_iff_getElem.mp hms_sorted) 0 (ms.length - 1)
          (by omega) (by omega) hlt_idx
        omega
    have hmem := hms_complete ps[0] hlast (hps_prime _ (List.getElem_mem hi)).1
      (hps_prime _ (List.getElem_mem hi)).2
    obtain ⟨j, hj, hmj⟩ := List.mem_iff_getElem.mp hmem
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · omega
    · have := (List.pairwise_iff_getElem.mp hms_sorted) 0 j (by omega) hj hjpos
      omega
  | succ k ih =>
    by_contra! hlt
    have hk_lt : k < ps.length := by omega
    have hprev := ih hk_lt
    have hpk_lt : ps[k] < ps[k + 1] :=
      (List.pairwise_iff_getElem.mp hps_sorted) k (k + 1) hk_lt hi (Nat.lt_succ_self k)
    have hlast : ps[k + 1] < ms.getLastD 0 := by
      rw [hlast_eq]
      rcases eq_or_lt_of_le (show k + 1 ≤ ms.length - 1 by omega) with heq | hlt_idx
      · have hsame : ms[ms.length - 1]'(by omega) = ms[k + 1]'(by omega) := by congr 1; omega
        omega
      · have := (List.pairwise_iff_getElem.mp hms_sorted) (k + 1) (ms.length - 1)
          (by omega) (by omega) hlt_idx
        omega
    have hmem := hms_complete ps[k + 1] hlast (hps_prime _ (List.getElem_mem hi)).1
      (hps_prime _ (List.getElem_mem hi)).2
    obtain ⟨j, hj, hmj⟩ := List.mem_iff_getElem.mp hmem
    by_cases hjk : j ≤ k
    · rcases eq_or_lt_of_le hjk with rfl | hlt_jk
      · omega
      · have := (List.pairwise_iff_getElem.mp hms_sorted) j k hj (by omega) hlt_jk
        omega
    · have hge : k + 1 ≤ j := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt_kj
      · omega
      · have := (List.pairwise_iff_getElem.mp hms_sorted) (k + 1) j (by omega) hj hlt_kj
        omega

private theorem euler_omega_lower_bound {n M : ℕ} (hn : n ≠ 0) (hab : 2 * n < sigma 1 n)
    (hcop : n.Coprime M) {ms : List ℕ}
    (hms_sorted : ms.Pairwise (· < ·))
    (hms_ge2 : ∀ x ∈ ms, 2 ≤ x)
    (hms_complete : ∀ x, x < ms.getLastD 0 → x.Prime → x.Coprime M → x ∈ ms)
    (hbound : ms.prod ≤ 2 * (ms.map (· - 1)).prod) :
    ms.length + 1 ≤ n.primeFactors.card := by
  by_contra! hlt
  have hle : n.primeFactors.card ≤ ms.length := by omega
  let ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = n.primeFactors.card := Finset.length_sort _
  have hps_prime : ∀ p ∈ ps, p.Prime ∧ p.Coprime M := fun p hp => by
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort _).mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem,
      hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hmem)⟩
  have hps_sorted : ps.Pairwise (· < ·) := by
    have hle_pw := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : ps.Nodup := Finset.sort_nodup _ _
    have := List.pairwise_and_iff.mpr ⟨hle_pw, hnd⟩
    exact this.imp fun {a b} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hdom := sorted_primes_dominate hps_prime hps_sorted hms_sorted hms_complete (by omega)
  let ms' := ms.take ps.length
  have hdom' : ∀ i (hi : i < ms'.length), 2 ≤ ms'[i] ∧ ms'[i] ≤ ps[i]'(by
      simp only [ms', List.length_take] at hi; omega) := fun i hi => by
    have hi_ps : i < ps.length := by simp only [ms', List.length_take] at hi; omega
    have hget : ms'[i] = ms[i]'(by omega) := List.getElem_take
    rw [hget]
    exact ⟨hms_ge2 _ (List.getElem_mem _), hdom i hi_ps⟩
  have hratio1 := list_prod_ratio_le ps ms' (by simp [ms', List.length_take]; omega) hdom'
  have hratio2 := take_ratio_le ms ps.length hms_ge2 (by omega)
  have hpos_ms'_pred : 0 < (ms'.map (· - 1)).prod := List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := hms_ge2 y (List.mem_of_mem_take hy); omega
  have hpos_ms' : 0 < ms'.prod := List.prod_pos fun x hx => by
    have := hms_ge2 x (List.mem_of_mem_take hx); omega
  have hpos_ms_pred : 0 < (ms.map (· - 1)).prod := List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := hms_ge2 y hy; omega
  have hps_vs_ms : ps.prod * (ms.map (· - 1)).prod ≤ ms.prod * (ps.map (· - 1)).prod := by
    have hcomb : (ps.prod * (ms'.map (· - 1)).prod) * (ms'.prod * (ms.map (· - 1)).prod) ≤
        (ms'.prod * (ps.map (· - 1)).prod) * (ms.prod * (ms'.map (· - 1)).prod) :=
      Nat.mul_le_mul hratio1 hratio2
    have hfac : (ms'.prod * (ms'.map (· - 1)).prod) * (ps.prod * (ms.map (· - 1)).prod) ≤
        (ms'.prod * (ms'.map (· - 1)).prod) * (ms.prod * (ps.map (· - 1)).prod) := by linarith
    exact Nat.le_of_mul_le_mul_left hfac (Nat.mul_pos hpos_ms' hpos_ms'_pred)
  have hps_le_2 : ps.prod ≤ 2 * (ps.map (· - 1)).prod := by
    have hmul : ps.prod * (ms.map (· - 1)).prod ≤ 2 * (ps.map (· - 1)).prod * (ms.map (· - 1)).prod :=
      calc ps.prod * (ms.map (· - 1)).prod
          ≤ ms.prod * (ps.map (· - 1)).prod := hps_vs_ms
        _ ≤ (2 * (ms.map (· - 1)).prod) * (ps.map (· - 1)).prod := Nat.mul_le_mul_right _ hbound
        _ = 2 * (ps.map (· - 1)).prod * (ms.map (· - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos_ms_pred
  have hnd_ps : ps.Nodup := Finset.sort_nodup _ _
  have hto_ps : ps.toFinset = n.primeFactors := by ext p; simp [ps]
  have hprod_eq : ∏ p ∈ n.primeFactors, p = ps.prod := by
    rw [← hto_ps, List.prod_toFinset _ hnd_ps]; simp
  have hpred_eq : ∏ p ∈ n.primeFactors, (p - 1) = (ps.map (· - 1)).prod := by
    rw [← hto_ps, List.prod_toFinset _ hnd_ps]
  have heul := euler_prod_le hn
  rw [hprod_eq, hpred_eq] at heul
  have hpos_ps_pred : 0 < (ps.map (· - 1)).prod := List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := (hps_prime y hy).1.two_le; omega
  have h1 : 2 * n * (ps.map (· - 1)).prod < sigma 1 n * (ps.map (· - 1)).prod :=
    Nat.mul_lt_mul_of_pos_right hab hpos_ps_pred
  have h2 : n * ps.prod ≤ n * (2 * (ps.map (· - 1)).prod) := Nat.mul_le_mul_left n hps_le_2
  linarith

private def checkCoprimeList (M : ℕ) (ms : List ℕ) : Bool :=
  let hi := ms.getLastD 0
  (List.range hi).all fun x =>
    if decide (Nat.Prime x) && Nat.gcd x M == 1 then ms.contains x else true

private theorem complete_of_checkCoprimeList {M : ℕ} {ms : List ℕ}
    (h : checkCoprimeList M ms = true) :
    ∀ x, x < ms.getLastD 0 → x.Prime → x.Coprime M → x ∈ ms := by
  intro x hlt hxp hxc
  have hall := List.all_eq_true.mp h x (List.mem_range.mpr hlt)
  have hcond : (decide (Nat.Prime x) && Nat.gcd x M == 1) = true := by
    simp [hxp, hxc.gcd_eq_one]
  rw [if_pos hcond] at hall
  exact List.contains_iff_mem.mp hall

private def msCoprime6 : List ℕ := [5, 7, 11, 13, 17, 19]
private def msCoprime30 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private theorem cert_coprime6 :
    msCoprime6.Pairwise (· < ·) ∧ (∀ x ∈ msCoprime6, 2 ≤ x) ∧
    checkCoprimeList 6 msCoprime6 = true ∧
    msCoprime6.prod ≤ 2 * (msCoprime6.map (· - 1)).prod := by decide +kernel

private theorem cert_coprime30 :
    msCoprime30.Pairwise (· < ·) ∧ (∀ x ∈ msCoprime30, 2 ≤ x) ∧
    checkCoprimeList 30 msCoprime30 = true ∧
    msCoprime30.prod ≤ 2 * (msCoprime30.map (· - 1)).prod := by decide +kernel

/-- Every odd abundant integer not divisible by `3` has at least `7` distinct prime factors. -/
theorem odd_abundant_not_three_omega_ge_seven {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (hab : 2 * n < sigma 1 n) : 7 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hcop6 : n.Coprime 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide]
    exact (Nat.coprime_two_right.mpr hn).mul_right
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
  exact euler_omega_lower_bound hn0 hab hcop6 cert_coprime6.1 cert_coprime6.2.1
    (complete_of_checkCoprimeList cert_coprime6.2.2.1) cert_coprime6.2.2.2

/-- Every odd abundant integer divisible by neither `3` nor `5` has at least `15` distinct
prime factors. -/
theorem odd_abundant_coprime_30_omega_ge_fifteen {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (h5 : ¬ 5 ∣ n) (hab : 2 * n < sigma 1 n) : 15 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hcop30 : n.Coprime 30 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by decide]
    exact ((Nat.coprime_two_right.mpr hn).mul_right
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm).mul_right
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
  exact euler_omega_lower_bound hn0 hab hcop30 cert_coprime30.1 cert_coprime30.2.1
    (complete_of_checkCoprimeList cert_coprime30.2.2.1) cert_coprime30.2.2.2

/- ### Part 4: Parity, coprimality, and divisor-gap obstructions -/

private theorem odd_sigma_prime_pow_iff {p : ℕ} (hp : p.Prime) (hpo : Odd p) (e : ℕ) :
    Odd (sigma 1 (p ^ e)) ↔ Even e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : Odd (p ^ (k + 1)) := hpo.pow
    constructor
    · intro hodd
      have hev : Even (∑ i ∈ Finset.range (k + 1), p ^ i) := by
        obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hpow
        exact ⟨a - b, by omega⟩
      have hnot_odd : ¬ Odd (∑ i ∈ Finset.range (k + 1), p ^ i) := Nat.not_odd_iff_even.mpr hev
      have hnot_ev : ¬ Even k := fun hk => hnot_odd (ih.mpr hk)
      obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hnot_ev
      exact ⟨t + 1, by omega⟩
    · intro hev
      have hnot_ev : ¬ Even k := by
        obtain ⟨t, ht⟩ := hev; intro ⟨u, hu⟩; omega
      have hnot_odd : ¬ Odd (∑ i ∈ Finset.range (k + 1), p ^ i) := fun h => hnot_ev (ih.mp h)
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hnot_odd
      obtain ⟨b, hb⟩ := hpow
      exact ⟨a + b, by omega⟩

private theorem odd_finset_prod_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    simp

/-- For any odd positive integer `m`, `σ(m)` is odd if and only if `m` is a perfect square. -/
theorem sigma_odd_iff_isSquare {m : ℕ} (hm : Odd m) :
    Odd (sigma 1 m) ↔ IsSquare m := by
  have hm0 : m ≠ 0 := by obtain ⟨k, rfl⟩ := hm; omega
  rw [sigma_prime_factor_product hm0, odd_finset_prod_iff]
  constructor
  · intro hall
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpo := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors hp)
    have hev := (odd_sigma_prime_pow_iff (Nat.prime_of_mem_primeFactors hp) hpo _).mp (hall p hp)
    obtain ⟨t, ht⟩ := hev
    rw [← pow_add, show m.factorization p / 2 + m.factorization p / 2 = m.factorization p by omega]
  · rintro ⟨k, rfl⟩ p hp
    have hk0 : k ≠ 0 := fun h => by subst h; simp at hm0
    have hpo := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors hp)
    rw [odd_sigma_prime_pow_iff (Nat.prime_of_mem_primeFactors hp) hpo]
    rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
    exact ⟨k.factorization p, rfl⟩

/-- The deficit `D = 2*m - σ(m)` of an odd deficient core `m` is odd iff `m` is a square. -/
theorem square_iff_odd_deficit {m D : ℕ} (hm : Odd m) (hD : sigma 1 m + D = 2 * m) :
    Odd D ↔ IsSquare m := by
  rw [← sigma_odd_iff_isSquare hm]
  constructor
  · intro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩
  · intro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩

/-- Whenever the odd core `m` is not a perfect square, `8 ∣ 2 * (m * p * q) + E`. -/
theorem non_square_mod_eight {m p q E : ℕ} (hm : Odd m) (hnsq : ¬ IsSquare m)
    (hp : Odd p) (hq : Odd q)
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E) :
    8 ∣ 2 * (m * p * q) + E := by
  have hev_s : Even (sigma 1 m) :=
    Nat.not_odd_iff_even.mp (fun h => hnsq ((sigma_odd_iff_isSquare hm).mp h))
  obtain ⟨a, ha⟩ := hev_s
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  refine ⟨a * (u + 1) * (v + 1), ?_⟩
  have h1 : 2 * (m * p * q) + E = sigma 1 m * ((p + 1) * (q + 1)) := by
    have : 2 * (m * p * q) = 2 * m * (p * q) := by ring
    omega
  rw [h1, ha, hu, hv]; ring

/-- In any two-prime-tail witness, `p` and `q` cannot divide `σ(m)` and `p` cannot divide `q + 1`. -/
theorem two_prime_tail_coprime_sigma {m p q E : ℕ} (hE : 0 < E) (hep : E < p) (hpq : p < q)
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E) :
    ¬ p ∣ sigma 1 m ∧ ¬ q ∣ sigma 1 m ∧ ¬ p ∣ (q + 1) := by
  have hp_dvd : ¬ p ∣ sigma 1 m * ((p + 1) * (q + 1)) := by
    intro hd
    rw [hbal] at hd
    have hd1 : p ∣ 2 * m * (p * q) := ⟨2 * m * q, by ring⟩
    have hdE : p ∣ E := (Nat.dvd_add_right hd1).mp hd
    have := Nat.le_of_dvd hE hdE
    omega
  have hq_dvd : ¬ q ∣ sigma 1 m * ((p + 1) * (q + 1)) := by
    intro hd
    rw [hbal] at hd
    have hd1 : q ∣ 2 * m * (p * q) := ⟨2 * m * p, by ring⟩
    have hdE : q ∣ E := (Nat.dvd_add_right hd1).mp hd
    have := Nat.le_of_dvd hE hdE
    omega
  exact ⟨fun h => hp_dvd (h.mul_right _), fun h => hq_dvd (h.mul_right _),
    fun h => hp_dvd ((h.mul_left _).mul_left _)⟩

/-- Prime divisibility obstruction: if `r ∣ m * p * q` is odd and `¬ r ∣ E / 2`, then
`r` cannot divide `σ(m) * ((p + 1) * (q + 1))`. -/
theorem not_dvd_sigma_of_not_dvd_half {m p q E r : ℕ} (hm : Odd m) (hp : Odd p) (hq : Odd q)
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E)
    (hr : r ∣ m * p * q) (hnd : ¬ r ∣ E / 2) :
    ¬ r ∣ sigma 1 m * ((p + 1) * (q + 1)) := by
  have hmod4 : E % 4 = 2 :=
    OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.odd_balance_mod_four hm hp hq hbal
  have hE2 : E = 2 * (E / 2) := by omega
  intro hd
  rw [hbal, hE2] at hd
  have hd1 : r ∣ 2 * m * (p * q) := by
    rcases hr with ⟨k, hk⟩
    exact ⟨2 * k, by linarith⟩
  have hd2 : r ∣ 2 * (E / 2) := (Nat.dvd_add_right hd1).mp hd
  have hro : Odd r := Odd.of_dvd_nat ((hm.mul hp).mul hq) hr
  exact hnd ((Nat.coprime_two_right.mpr hro).dvd_of_dvd_mul_left hd2)

/-- Universal two-divisor gap obstruction: no complementary divisor pair `{d, E - d}` can
both divide `m` (with `2 * d ≠ E`), and for `E = 6` we have `¬ 5 ∣ m`. -/
theorem two_prime_tail_gap_obstructions {m E : ℕ} (hm0 : m ≠ 0)
    (hgap : ∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E) :
    (∀ d ∈ m.divisors, d < E → 2 * d ≠ E → ¬ (E - d) ∣ m) ∧
    (E = 6 → ¬ 5 ∣ m) := by
  have hpair : ∀ d ∈ m.divisors, d < E → 2 * d ≠ E → ¬ (E - d) ∣ m := by
    intro d hd hlt hne hd2
    have hmem2 : E - d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd2, hm0⟩
    have hsub : ({d, E - d} : Finset ℕ) ⊆ m.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ x ∈ ({d, E - d} : Finset ℕ), x = E := by
      rw [Finset.sum_pair (by omega)]; omega
    exact hgap {d, E - d} hsub hsum
  refine ⟨hpair, fun hE6 h5 => ?_⟩
  subst hE6
  exact hpair 1 (Nat.one_mem_divisors.mpr hm0) (by decide) (by decide) h5

/-- Every two-prime-tail witness `n = m * p * q` is an odd weird number. -/
theorem two_prime_tail_weird {m p q E : ℕ} (hm : Odd m) (hp : p.Prime) (hq : q.Prime)
    (hE : 2 ≤ E) (hep : E < p) (hpq : p < q) (hcop : m.Coprime (p * q))
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E)
    (hgap : ∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E) :
    Odd (m * p * q) ∧ (m * p * q).Weird := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hn_odd : Odd (m * p * q) := (hm.mul hpo).mul hqo
  have hn_pos : 0 < m * p * q := by obtain ⟨k, hk⟩ := hn_odd; omega
  have hsig_n : sigma 1 (m * p * q) = 2 * (m * p * q) + E := by
    have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have h1 : sigma 1 (m * (p * q)) = sigma 1 m * sigma 1 (p * q) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    have h2 : sigma 1 (p * q) = sigma 1 p * sigma 1 q :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_pq
    have hsp : sigma 1 p = p + 1 := by
      have := sigma_one_apply_prime_pow hp (i := 1)
      simp [Finset.sum_range_succ] at this
      omega
    have hsq : sigma 1 q = q + 1 := by
      have := sigma_one_apply_prime_pow hq (i := 1)
      simp [Finset.sum_range_succ] at this
      omega
    rw [mul_assoc, h1, h2, hsp, hsq, hbal]; ring
  refine ⟨hn_odd, Nat.abundant_iff_sum_divisors.mpr (by rw [← sigma_one_apply, hsig_n]; omega), ?_⟩
  rintro ⟨_, S, hS_sub, hS_sum⟩
  let T := (m * p * q).properDivisors \ S
  have hT_sum : ∑ d ∈ T, d = E := by
    have hsd := Finset.sum_sdiff (f := fun x => x) hS_sub
    have htot := sum_properDivisors_add_self_eq_sigma hn_pos
    dsimp only [T]
    omega
  have hT_sub : T ⊆ m.divisors := by
    intro d hd
    have hd_prop := Nat.mem_properDivisors.mp (Finset.sdiff_subset hd)
    have hd_le_E : d ≤ E := by
      have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
      omega
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_prop.1 hn_pos
    have hnd_p : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd hd_pos h; omega
    have hnd_q : ¬ q ∣ d := fun h => by have := Nat.le_of_dvd hd_pos h; omega
    have hcop_dp : d.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd_p).symm
    have hcop_dq : d.Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd_q).symm
    have hd_dvd_m : d ∣ m :=
      (hcop_dp.mul_right hcop_dq).dvd_of_dvd_mul_right (by rw [← mul_assoc]; exact hd_prop.1)
    exact Nat.mem_divisors.mpr ⟨hd_dvd_m, by obtain ⟨k, rfl⟩ := hm; omega⟩
  exact hgap T hT_sub hT_sum

/- ### Part 5: Unconditional `3 ≤ m.primeFactors.card` (`5 ≤ ω(m * p * q)`) -/

private theorem card_primeFactors_mul_two_primes {m p q : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (hcop : m.Coprime (p * q)) :
    (m * p * q).primeFactors.card = m.primeFactors.card + 2 := by
  have hp_not : p ∉ m.primeFactors := fun h => by
    have h1 := Nat.dvd_of_mem_primeFactors h
    have h2 : p ∣ p * q := dvd_mul_right p q
    have := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hq_not : q ∉ m.primeFactors := fun h => by
    have h1 := Nat.dvd_of_mem_primeFactors h
    have h2 : q ∣ p * q := dvd_mul_left q p
    have := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at this
    exact hq.not_dvd_one this
  have hpf : (m * p * q).primeFactors = insert q (insert p m.primeFactors) := by
    rw [Nat.primeFactors_mul (mul_ne_zero hm0 hp.ne_zero) hq.ne_zero,
        Nat.primeFactors_mul hm0 hp.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x; simp [or_left_comm]
  rw [hpf, Finset.card_insert_of_notMem (by simp [hq_not, hpq.ne']),
      Finset.card_insert_of_notMem hp_not]

private theorem sigma_19936875 : sigma 1 (3 ^ 1 * 5 ^ 4 * 7 ^ 3 * 31 ^ 1) = 39987200 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_7686525 : sigma 1 (3 ^ 1 * 5 ^ 2 * 11 ^ 4 * 7 ^ 1) = 15976160 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_6825 : sigma 1 (3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 7 ^ 1) = 13888 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_151725 : sigma 1 (3 ^ 1 * 5 ^ 2 * 17 ^ 2 * 7 ^ 1) = 304544 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_90024375 : sigma 1 (3 ^ 1 * 5 ^ 4 * 19 ^ 3 * 7 ^ 1) = 180942080 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_17419523 : sigma 1 (3 ^ 5 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1) = 34944000 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_351351 : sigma 1 (3 ^ 3 * 13 ^ 2 * 7 ^ 1 * 11 ^ 1) = 702720 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem sigma_243243 : sigma 1 (3 ^ 5 * 13 ^ 1 * 7 ^ 1 * 11 ^ 1) = 489216 := by
  rw [sigma_four_pow_mul (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      sigma_pp_val (by decide), sigma_pp_val (by decide), sigma_pp_val (by decide),
      sigma_pp_val (by decide)]
  decide

private theorem three_dvd_sigma_prime_pow_mod_two {p e : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (he : Odd e) : 3 ∣ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ := he
  suffices h : ∀ j : ℕ, 3 ∣ ∑ i ∈ Finset.range (2 * j + 2), p ^ i from h k
  intro j
  induction j with
  | zero =>
    simp only [Nat.mul_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one]
    omega
  | succ t ih =>
    rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : 3 ∣ p ^ (2 * t + 2) + p ^ (2 * t + 3) := by
      have : p ^ (2 * t + 2) + p ^ (2 * t + 3) = p ^ (2 * t + 2) * (1 + p) := by
        rw [pow_succ]; ring
      rw [this]
      exact (show 3 ∣ 1 + p by omega).mul_left _
    rw [add_assoc]
    exact dvd_add ih hpair

private theorem two_prime_omega2_p3 {m q E r1 r2 a b : ℕ}
    (hm : Odd m) (hq : q.Prime) (hqo : Odd q) (hE : 2 ≤ E) (hep : E < 3) (hpq : 3 < q)
    (hr1 : r1.Prime) (hr2 : r2.Prime) (hr12 : r1 < r2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpf_m : m.primeFactors = {r1, r2}) (hm_eq : m = r1 ^ a * r2 ^ b)
    (hr1_ge3 : 3 ≤ r1) (hne_r1p : r1 ≠ 3) (hne_r2q : r2 ≠ q)
    (hsig_m : sigma 1 m = sigma 1 (r1 ^ a) * sigma 1 (r2 ^ b))
    (hsig_n : sigma 1 (m * 3 * q) = 2 * (m * 3 * q) + E)
    (hn_pos : 0 < m * 3 * q)
    (hbal : sigma 1 m * ((3 + 1) * (q + 1)) = 2 * m * (3 * q) + E)
    (hr1_b : sigma 1 (r1 ^ a) * (r1 - 1) < r1 ^ a * r1)
    (hr2_b : sigma 1 (r2 ^ b) * (r2 - 1) < r2 ^ b * r2)
    (hstrict_4 : 2 * (r1 - 1) * (r2 - 1) * 3 * q < r1 * r2 * (3 + 1) * (q + 1)) : False := by
  have hE2 : E = 2 := by omega
  subst hE2
  have hnodvd : ∀ (r : ℕ), r ∣ m * 3 * q → ¬ r ∣ 2 / 2 → ¬ r ∣ sigma 1 m * ((3 + 1) * (q + 1)) :=
    fun r hr hnd => not_dvd_sigma_of_not_dvd_half hm (by decide) hqo hbal hr hnd
  have hq_ge5 : 5 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
  have hq_ne5 : q ≠ 5 := fun h => by
    subst h
    exact hnodvd 3 ⟨m * 5, by ring⟩ (by decide)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 3 ∣ 5 + 1) _) _)
  have hq_ge7 : 7 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
  have hr1_ge5 : 5 ≤ r1 := by
    have hro : Odd r1 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
    obtain ⟨k, hk⟩ := hro; omega
  have hr1_eq5 : r1 = 5 := by
    by_contra hne
    have h7 : 7 ≤ r1 := by
      have hro : Odd r1 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
      obtain ⟨k, hk⟩ := hro; omega
    have h11 : 11 ≤ r2 := by
      have hro : Odd r2 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
      have h9 : r2 ≠ 9 := fun h => by subst h; exact absurd hr2 (by decide)
      obtain ⟨k, hk⟩ := hro; omega
    have h1_6 : 6 * r1 ≤ 7 * (r1 - 1) := by omega
    have h2_10 : 10 * r2 ≤ 11 * (r2 - 1) := by omega
    have hq_7 : (q + 1) * 7 ≤ 8 * q := by omega
    have hprod1 : (6 * r1) * (10 * r2) ≤ (7 * (r1 - 1)) * (11 * (r2 - 1)) :=
      Nat.mul_le_mul h1_6 h2_10
    have hprod2 : (6 * r1 * (10 * r2)) * ((q + 1) * 7) ≤
        (7 * (r1 - 1) * (11 * (r2 - 1))) * (8 * q) :=
      Nat.mul_le_mul hprod1 hq_7
    have hle : 420 * (r1 * r2 * (q + 1)) ≤ 616 * ((r1 - 1) * (r2 - 1) * q) := by
      calc 420 * (r1 * r2 * (q + 1)) = (6 * r1 * (10 * r2)) * ((q + 1) * 7) := by ring
        _ ≤ (7 * (r1 - 1) * (11 * (r2 - 1))) * (8 * q) := hprod2
        _ = 616 * ((r1 - 1) * (r2 - 1) * q) := by ring
    have hlt : 630 * ((r1 - 1) * (r2 - 1) * q) < 420 * (r1 * r2 * (q + 1)) := by
      have h1 : 6 * ((r1 - 1) * (r2 - 1) * q) < 4 * (r1 * r2 * (q + 1)) := by
        have ha1 : 6 * ((r1 - 1) * (r2 - 1) * q) = 2 * (r1 - 1) * (r2 - 1) * 3 * q := by ring
        have ha2 : 4 * (r1 * r2 * (q + 1)) = r1 * r2 * (3 + 1) * (q + 1) := by ring
        omega
      omega
    omega
  subst hr1_eq5
  have ha_even : Even a := by
    by_contra hnot
    have hodd_a := Nat.not_even_iff_odd.mp hnot
    have h3_sig := three_dvd_sigma_prime_pow_mod_two (by decide : Nat.Prime 5) (by decide) hodd_a
    exact hnodvd 3 ⟨m * q, by ring⟩ (by decide) (by rw [hsig_m]; exact (h3_sig.mul_right _).mul_right _)
  have ha2 : 2 ≤ a := by obtain ⟨t, ht⟩ := ha_even; omega
  have hq_mod3 : q % 3 = 1 := by
    have h3_nd : ¬ 3 ∣ q + 1 := fun hd =>
      hnodvd 3 ⟨m * q, by ring⟩ (by decide) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
    have hq_ne3 : q ≠ 3 := by omega
    have h3_ndq : ¬ 3 ∣ q := fun hd => hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd).symm
    omega
  have hq_mod5 : ¬ 5 ∣ q + 1 := fun hd =>
    hnodvd 5 (by rw [hm_eq]; exact ⟨5 ^ (a - 1) * r2 ^ b * 3 * q, by
      have : 5 ^ a = 5 * 5 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
      rw [this]; ring⟩) (by decide) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
  have hq_ndr2 : ¬ r2 ∣ q + 1 := fun hd =>
    hnodvd r2 (by rw [hm_eq]; exact ⟨5 ^ a * r2 ^ (b - 1) * 3 * q, by
      have : r2 ^ b = r2 * r2 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
      rw [this]; ring⟩) (by
        have : (2 : ℕ) / 2 = 1 := by decide
        rw [this]; exact hr2.not_dvd_one) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
  have hstrict_5 : 6 * (r2 - 1) * q < 5 * r2 * (q + 1) := by linarith
  have h7_case : r2 = 7 ∨ q = 7 := by
    by_contra hneither
    have hr2_ne7 : r2 ≠ 7 := fun h => hneither (Or.inl h)
    have hq_ne7 : q ≠ 7 := fun h => hneither (Or.inr h)
    have hr2_ge11 : 11 ≤ r2 := by
      have hro : Odd r2 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
      have h9 : r2 ≠ 9 := fun h => by subst h; exact absurd hr2 (by decide)
      obtain ⟨k, hk⟩ := hro; omega
    have hq_ge13 : 13 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
    have m1 : 10 * r2 ≤ 11 * (r2 - 1) := by omega
    have m2 : 13 * (q + 1) ≤ 14 * q := by omega
    have hprod : (10 * r2) * (13 * (q + 1)) ≤ (11 * (r2 - 1)) * (14 * q) := Nat.mul_le_mul m1 m2
    have hle : 130 * (r2 * (q + 1)) ≤ 154 * ((r2 - 1) * q) := by
      calc 130 * (r2 * (q + 1)) = (10 * r2) * (13 * (q + 1)) := by ring
        _ ≤ (11 * (r2 - 1)) * (14 * q) := hprod
        _ = 154 * ((r2 - 1) * q) := by ring
    have hlt : 156 * ((r2 - 1) * q) < 130 * (r2 * (q + 1)) := by
      have ha1 : 6 * ((r2 - 1) * q) = 6 * (r2 - 1) * q := by ring
      have ha2 : 5 * (r2 * (q + 1)) = 5 * r2 * (q + 1) := by ring
      omega
    omega
  rcases h7_case with rfl | rfl
  · have hq_lt35 : q < 35 := by omega
    have hq_eq31 : q = 31 := by
      interval_cases q
      all_goals first
        | rfl
        | exact absurd hq (by decide)
        | omega
    subst hq_eq31
    have ha_ne2 : a ≠ 2 := fun h => by
      subst h
      have h31_sig : 31 ∣ sigma 1 (5 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
      exact hnodvd 31 ⟨m * 3, by ring⟩ (by decide) (by rw [hsig_m]; exact (h31_sig.mul_right _).mul_right _)
    have ha4 : 4 ≤ a := by obtain ⟨t, ht⟩ := ha_even; omega
    have hb_ne1 : b ≠ 1 := fun h => by
      subst h
      have hs7 : sigma 1 (7 ^ 1) = 8 := by rw [sigma_pp_val (by decide)]; decide
      rw [hsig_m, hs7, hm_eq] at hbal
      have h1 : 4 * (sigma 1 (5 ^ a) * 8 * (4 * 32)) < 5 * 5 ^ a * 8 * 128 := by linarith
      have h2 : 4 * (2 * (5 ^ a * 7 ^ 1) * (3 * 31) + 2) = 5208 * 5 ^ a + 8 := by ring
      omega
    have hb_ne2 : b ≠ 2 := fun h => by
      subst h
      have h3_sig : 3 ∣ sigma 1 (7 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
      exact hnodvd 3 ⟨m * 31, by ring⟩ (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
    have hb3 : 3 ≤ b := by omega
    have hdvd : 3 ^ 1 * 5 ^ 4 * 7 ^ 3 * 31 ^ 1 ∣ m * 3 * 31 := by
      rw [hm_eq, show 5 ^ a * 7 ^ b * 3 * 31 = 3 ^ 1 * 5 ^ a * 7 ^ b * 31 ^ 1 by ring]
      exact pow_dvd_four_prod le_rfl ha4 hb3 le_rfl
    have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_19936875]; decide)
    rw [sigma_19936875, hsig_n] at hex; omega
  · have hr2_lt21 : r2 < 21 := by omega
    have hr2_cases : r2 = 11 ∨ r2 = 13 ∨ r2 = 17 ∨ r2 = 19 := by
      interval_cases r2
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hr2 (by decide)
        | omega
    rcases hr2_cases with rfl | rfl | rfl | rfl
    · have hb_even : Even b := by
        by_contra hnot
        have h3_sig := three_dvd_sigma_prime_pow_mod_two (by decide : Nat.Prime 11) (by decide)
          (Nat.not_even_iff_odd.mp hnot)
        exact hnodvd 3 ⟨m * 7, by ring⟩ (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
      have hb_ne2 : b ≠ 2 := fun h => by
        subst h
        have h7_sig : 7 ∣ sigma 1 (11 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
        exact hnodvd 7 ⟨m * 3, by ring⟩ (by decide) (by rw [hsig_m]; exact (h7_sig.mul_left _).mul_right _)
      have hb4 : 4 ≤ b := by obtain ⟨t, ht⟩ := hb_even; omega
      have hdvd : 3 ^ 1 * 5 ^ 2 * 11 ^ 4 * 7 ^ 1 ∣ m * 3 * 7 := by
        rw [hm_eq, show 5 ^ a * 11 ^ b * 3 * 7 = 3 ^ 1 * 5 ^ a * 11 ^ b * 7 ^ 1 by ring]
        exact pow_dvd_four_prod le_rfl ha2 hb4 le_rfl
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_7686525]; decide)
      rw [sigma_7686525, hsig_n] at hex; omega
    · have hdvd : 3 ^ 1 * 5 ^ 2 * 13 ^ 1 * 7 ^ 1 ∣ m * 3 * 7 := by
        rw [hm_eq, show 5 ^ a * 13 ^ b * 3 * 7 = 3 ^ 1 * 5 ^ a * 13 ^ b * 7 ^ 1 by ring]
        exact pow_dvd_four_prod le_rfl ha2 hb le_rfl
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_6825]; decide)
      rw [sigma_6825, hsig_n] at hex; omega
    · have hb_even : Even b := by
        by_contra hnot
        have h3_sig := three_dvd_sigma_prime_pow_mod_two (by decide : Nat.Prime 17) (by decide)
          (Nat.not_even_iff_odd.mp hnot)
        exact hnodvd 3 ⟨m * 7, by ring⟩ (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
      have hb2 : 2 ≤ b := by obtain ⟨t, ht⟩ := hb_even; omega
      have hdvd : 3 ^ 1 * 5 ^ 2 * 17 ^ 2 * 7 ^ 1 ∣ m * 3 * 7 := by
        rw [hm_eq, show 5 ^ a * 17 ^ b * 3 * 7 = 3 ^ 1 * 5 ^ a * 17 ^ b * 7 ^ 1 by ring]
        exact pow_dvd_four_prod le_rfl ha2 hb2 le_rfl
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_151725]; decide)
      rw [sigma_151725, hsig_n] at hex; omega
    · have hb_ne1 : b ≠ 1 := fun h => by
        subst h
        have h5_sig : 5 ∣ sigma 1 (19 ^ 1) := by rw [sigma_pp_val (by decide)]; decide
        have h5_m : 5 ∣ m * 3 * 7 := by
          rw [hm_eq]; exact ⟨5 ^ (a - 1) * 19 ^ 1 * 3 * 7, by
            have : 5 ^ a = 5 * 5 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
            rw [this]; ring⟩
        exact hnodvd 5 h5_m (by decide) (by rw [hsig_m]; exact (h5_sig.mul_left _).mul_right _)
      have hb_ne2 : b ≠ 2 := fun h => by
        subst h
        have h3_sig : 3 ∣ sigma 1 (19 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
        exact hnodvd 3 ⟨m * 7, by ring⟩ (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
      have hb3 : 3 ≤ b := by omega
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have hs5 : sigma 1 (5 ^ 2) = 31 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_m, hs5, hm_eq] at hbal
        have h1 : 18 * (31 * sigma 1 (19 ^ b) * (4 * 8)) < 18848 * 19 ^ b := by linarith
        have h2 : 18 * (2 * (5 ^ 2 * 19 ^ b) * (3 * 7) + 2) = 18900 * 19 ^ b + 36 := by ring
        omega
      · have ha4 : 4 ≤ a := by obtain ⟨t, ht⟩ := ha_even; omega
        have hdvd : 3 ^ 1 * 5 ^ 4 * 19 ^ 3 * 7 ^ 1 ∣ m * 3 * 7 := by
          rw [hm_eq, show 5 ^ a * 19 ^ b * 3 * 7 = 3 ^ 1 * 5 ^ a * 19 ^ b * 7 ^ 1 by ring]
          exact pow_dvd_four_prod le_rfl ha4 hb3 le_rfl
        have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_90024375]; decide)
        rw [sigma_90024375, hsig_n] at hex; omega

private theorem two_prime_omega2_r2_5 {m p q E a b : ℕ}
    (hm : Odd m) (hm0 : m ≠ 0) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hE : 2 ≤ E) (hmod4 : E % 4 = 2) (hep : E < p) (hpq : p < q) (hp_ge7 : 7 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm_eq : m = 3 ^ a * 5 ^ b)
    (hsig_m : sigma 1 m = sigma 1 (3 ^ a) * sigma 1 (5 ^ b))
    (hsig_n : sigma 1 (m * p * q) = 2 * (m * p * q) + E)
    (hn_pos : 0 < m * p * q)
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E)
    (hgap : ∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E)
    (hr2_b : sigma 1 (5 ^ b) * (5 - 1) < 5 ^ b * 5)
    (hstrict_3 : 4 * (5 - 1) * p * q < 3 * 5 * (p + 1) * (q + 1)) : False := by
  have hnodvd : ∀ (r : ℕ), r ∣ m * p * q → ¬ r ∣ E / 2 → ¬ r ∣ sigma 1 m * ((p + 1) * (q + 1)) :=
    fun r hr hnd => not_dvd_sigma_of_not_dvd_half hm hpo hqo hbal hr hnd
  have h3_dvd_m : 3 ∣ m := by rw [hm_eq]; exact (dvd_pow_self 3 (by omega)).mul_right _
  have h3_dvd_n' : 3 ∣ m * p * q := (h3_dvd_m.mul_right p).mul_right q
  have h5_dvd_m : 5 ∣ m := by rw [hm_eq]; exact (dvd_pow_self 5 (by omega)).mul_left _
  have h5_dvd_n : 5 ∣ m * p * q := (h5_dvd_m.mul_right p).mul_right q
  have hgap_pair := (two_prime_tail_gap_obstructions hm0 hgap).1
  have hmod3_p : p % 3 = 2 → 3 ∣ E := fun hp3 => by
    by_contra h3E
    have h3_nd : ¬ 3 ∣ E / 2 := fun h => h3E (by omega)
    exact hnodvd 3 h3_dvd_n' h3_nd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega : 3 ∣ p + 1) _) _)
  have hmod3_q : q % 3 = 2 → 3 ∣ E := fun hq3 => by
    by_contra h3E
    have h3_nd : ¬ 3 ∣ E / 2 := fun h => h3E (by omega)
    exact hnodvd 3 h3_dvd_n' h3_nd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by omega : 3 ∣ q + 1) _) _)
  have hE_ne6 : E ≠ 6 := fun h => (two_prime_tail_gap_obstructions hm0 hgap).2 h h5_dvd_m
  have hE_ne18 : E ≠ 18 := fun h => by
    subst h
    have h15 : 15 ∣ m := by
      rw [hm_eq, show (15 : ℕ) = 3 ^ 1 * 5 ^ 1 by decide]
      exact mul_dvd_mul (Nat.pow_dvd_pow 3 ha) (Nat.pow_dvd_pow 5 hb)
    exact hgap_pair 3 (Nat.mem_divisors.mpr ⟨h3_dvd_m, hm0⟩) (by decide) (by decide) h15
  have hp_le29 : p ≤ 29 := by
    by_contra! hgt
    have hp31 : 31 ≤ p := by obtain ⟨k, hk⟩ := hpo; omega
    have hq37 : 37 ≤ q := by
      have h33 : q ≠ 33 := fun h => by subst h; exact absurd hq (by decide)
      have h35 : q ≠ 35 := fun h => by subst h; exact absurd hq (by decide)
      obtain ⟨k, hk⟩ := hqo; omega
    have m2 : 31 * (p + 1) ≤ 32 * p := by omega
    have m3 : 37 * (q + 1) ≤ 38 * q := by omega
    have hprod : (31 * (p + 1)) * (37 * (q + 1)) ≤ (32 * p) * (38 * q) := Nat.mul_le_mul m2 m3
    linarith
  have hp_cases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      | exact absurd hp (by decide)
  have ha1_kill : ∀ (p0 : ℕ), p = p0 → 13 ≤ p0 → a ≠ 1 := fun p0 hp0 hp13 ha1_eq => by
    subst hp0; subst ha1_eq
    have hs3 : sigma 1 (3 ^ 1) = 4 := by rw [sigma_pp_val (by decide)]; decide
    have hq17 : 17 ≤ q := by
      have h15 : q ≠ 15 := fun h => by subst h; exact absurd hq (by decide)
      obtain ⟨k, hk⟩ := hqo; omega
    rw [hsig_m, hs3, hm_eq] at hbal
    have h1 : 4 * (4 * sigma 1 (5 ^ b) * ((p + 1) * (q + 1))) <
        4 * 5 * 5 ^ b * ((p + 1) * (q + 1)) := by
      have hpos : 0 < (p + 1) * (q + 1) := by positivity
      have := Nat.mul_lt_mul_of_pos_right hr2_b hpos
      linarith
    have h2 : 4 * (2 * (3 ^ 1 * 5 ^ b) * (p * q)) < 20 * 5 ^ b * ((p + 1) * (q + 1)) := by linarith
    have h3 : 6 * (p * q) < 5 * ((p + 1) * (q + 1)) := by
      have : 5 ^ b * (24 * (p * q)) < 5 ^ b * (20 * ((p + 1) * (q + 1))) := by linarith
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have m2 : 13 * (p + 1) ≤ 14 * p := by omega
    have m3 : 17 * (q + 1) ≤ 18 * q := by omega
    have hprod : (13 * (p + 1)) * (17 * (q + 1)) ≤ (14 * p) * (18 * q) := Nat.mul_le_mul m2 m3
    linarith
  have hE_ne10 : 13 ≤ p → E ≠ 10 := fun hp13 hE10 => by
    subst hE10
    have ha2 : 2 ≤ a := by have := ha1_kill p rfl hp13; omega
    have h9 : 9 ∣ m := by
      rw [hm_eq, show (9 : ℕ) = 3 ^ 2 by decide]
      exact (Nat.pow_dvd_pow 3 ha2).mul_right _
    exact hgap_pair 1 (Nat.one_mem_divisors.mpr hm0) (by decide) (by decide) h9
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hE2 : E = 2 := by omega
    subst hE2
    have hb_even : Even b := by
      by_contra hnot
      have h3_sig := three_dvd_sigma_prime_pow_mod_two (by decide : Nat.Prime 5) (by decide)
        (Nat.not_even_iff_odd.mp hnot)
      exact hnodvd 3 h3_dvd_n' (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
    have hb2 : 2 ≤ b := by obtain ⟨t, ht⟩ := hb_even; omega
    have ha_eq1 : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have hdvd : 1575 ∣ m * 7 * q := by
        rw [hm_eq, show (1575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 1 by decide]
        exact (pow_dvd_three_prod ha2 hb2 le_rfl).mul_right q
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_1575]; decide)
      rw [sigma_1575, hsig_n] at hex; omega
    subst ha_eq1
    have hs3 : sigma 1 (3 ^ 1) = 4 := by rw [sigma_pp_val (by decide)]; decide
    rw [hsig_m, hs3, hm_eq] at hbal
    have hq_lt20 : q < 20 := by
      have hpos : 0 < 8 * (q + 1) := by positivity
      have h1 : 4 * sigma 1 (5 ^ b) * (8 * (q + 1)) * 4 < 4 * (5 ^ b * 5) * (8 * (q + 1)) := by
        have := Nat.mul_lt_mul_of_pos_right hr2_b hpos; linarith
      have h2 : 4 * (2 * (3 ^ 1 * 5 ^ b) * (7 * q)) < 160 * 5 ^ b * (q + 1) := by linarith
      have h3 : 5 ^ b * (168 * q) < 5 ^ b * (160 * (q + 1)) := by linarith
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hq_cases : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
      interval_cases q
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hq (by decide)
    rcases hq_cases with rfl | rfl | rfl | rfl
    · have := hmod3_q (by decide); omega
    · exact hnodvd 7 ⟨m * 13, by ring⟩ (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 7 ∣ 13 + 1) _) _)
    · have := hmod3_q (by decide); omega
    · exact hnodvd 5 h5_dvd_n (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 5 ∣ 19 + 1) _) _)
  · have := hmod3_p (by decide); omega
  · have hE2 : E = 2 := by have := hE_ne10 (by decide); omega
    subst hE2
    have hb_even : Even b := by
      by_contra hnot
      have h3_sig := three_dvd_sigma_prime_pow_mod_two (by decide : Nat.Prime 5) (by decide)
        (Nat.not_even_iff_odd.mp hnot)
      exact hnodvd 3 h3_dvd_n' (by decide) (by rw [hsig_m]; exact (h3_sig.mul_left _).mul_right _)
    have hb2 : 2 ≤ b := by obtain ⟨t, ht⟩ := hb_even; omega
    have ha_ne1 := ha1_kill 13 rfl (by decide)
    have ha_ne2 : a ≠ 2 := fun h => by
      subst h
      have h13_sig : 13 ∣ sigma 1 (3 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
      exact hnodvd 13 ⟨m * q, by ring⟩ (by decide) (by rw [hsig_m]; exact (h13_sig.mul_right _).mul_right _)
    have ha_ne3 : a ≠ 3 := fun h => by
      subst h
      have h5_sig : 5 ∣ sigma 1 (3 ^ 3) := by rw [sigma_pp_val (by decide)]; decide
      exact hnodvd 5 h5_dvd_n (by decide) (by rw [hsig_m]; exact (h5_sig.mul_right _).mul_right _)
    have ha_lt5 : a < 5 := by
      by_contra! ha5
      have hdvd : 78975 ∣ m * 13 * q := by
        rw [hm_eq, show (78975 : ℕ) = 3 ^ 5 * 5 ^ 2 * 13 ^ 1 by decide]
        exact (pow_dvd_three_prod ha5 hb2 le_rfl).mul_right q
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_78975]; decide)
      rw [sigma_78975, hsig_n] at hex; omega
    have ha4 : a = 4 := by omega
    subst ha4
    have hb_lt3 : b < 3 := by
      by_contra! hb3
      have hdvd : 131625 ∣ m * 13 * q := by
        rw [hm_eq, show (131625 : ℕ) = 3 ^ 4 * 5 ^ 3 * 13 ^ 1 by decide]
        exact (pow_dvd_three_prod le_rfl hb3 le_rfl).mul_right q
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_131625]; decide)
      rw [sigma_131625, hsig_n] at hex; omega
    have hb_eq2 : b = 2 := by omega
    subst hb_eq2
    have hs3 : sigma 1 (3 ^ 4) = 121 := by rw [sigma_pp_val (by decide)]; decide
    have hs5 : sigma 1 (5 ^ 2) = 31 := by rw [sigma_pp_val (by decide)]; decide
    rw [hsig_m, hs3, hs5, hm_eq] at hbal
    omega
  · have := hmod3_p (by decide); omega
  · have h5E : 5 ∣ E / 2 := by
      by_contra hnd
      exact hnodvd 5 h5_dvd_n hnd
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 5 ∣ 19 + 1) _) _)
    have hE10 : E = 10 := by omega
    exact hE_ne10 (by decide) hE10
  · have := hmod3_p (by decide); omega
  · have h3E := hmod3_p (by decide)
    have h5E : 5 ∣ E / 2 := by
      by_contra hnd
      exact hnodvd 5 h5_dvd_n hnd
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 5 ∣ 29 + 1) _) _)
    omega

private theorem two_prime_omega2_r2_7_11_13 {m p q E r2 a b : ℕ}
    (hm : Odd m) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hE : 2 ≤ E) (hmod4 : E % 4 = 2) (hep : E < p) (hpq : p < q) (hp_ge7 : 7 ≤ p)
    (hr2_cases : r2 = 7 ∨ r2 = 11 ∨ r2 = 13) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm_eq : m = 3 ^ a * r2 ^ b) (hne_r2p : r2 ≠ p) (hne_r2q : r2 ≠ q)
    (hsig_m : sigma 1 m = sigma 1 (3 ^ a) * sigma 1 (r2 ^ b))
    (hsig_n : sigma 1 (m * p * q) = 2 * (m * p * q) + E)
    (hn_pos : 0 < m * p * q)
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E)
    (hr1_b : sigma 1 (3 ^ a) * (3 - 1) < 3 ^ a * 3)
    (hr2_b : sigma 1 (r2 ^ b) * (r2 - 1) < r2 ^ b * r2)
    (hstrict_3 : 4 * (r2 - 1) * p * q < 3 * r2 * (p + 1) * (q + 1)) : False := by
  have hnodvd : ∀ (r : ℕ), r ∣ m * p * q → ¬ r ∣ E / 2 → ¬ r ∣ sigma 1 m * ((p + 1) * (q + 1)) :=
    fun r hr hnd => not_dvd_sigma_of_not_dvd_half hm hpo hqo hbal hr hnd
  have h3_dvd_m : 3 ∣ m := by rw [hm_eq]; exact (dvd_pow_self 3 (by omega)).mul_right _
  have h3_dvd_n' : 3 ∣ m * p * q := (h3_dvd_m.mul_right p).mul_right q
  have hmod3_p : p % 3 = 2 → 3 ∣ E := fun hp3 => by
    by_contra h3E
    have h3_nd : ¬ 3 ∣ E / 2 := fun h => h3E (by omega)
    exact hnodvd 3 h3_dvd_n' h3_nd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega : 3 ∣ p + 1) _) _)
  have hmod3_q : q % 3 = 2 → 3 ∣ E := fun hq3 => by
    by_contra h3E
    have h3_nd : ¬ 3 ∣ E / 2 := fun h => h3E (by omega)
    exact hnodvd 3 h3_dvd_n' h3_nd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by omega : 3 ∣ q + 1) _) _)
  rcases hr2_cases with rfl | rfl | rfl
  · have h7_dvd_m : 7 ∣ m := by rw [hm_eq]; exact (dvd_pow_self 7 (by omega)).mul_left _
    have h7_dvd_n : 7 ∣ m * p * q := (h7_dvd_m.mul_right p).mul_right q
    have hp_eq11 : p = 11 := by
      by_contra hne
      have hp13 : 13 ≤ p := by
        have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
        obtain ⟨k, hk⟩ := hpo; omega
      have hq17 : 17 ≤ q := by
        have h15 : q ≠ 15 := fun h => by subst h; exact absurd hq (by decide)
        obtain ⟨k, hk⟩ := hqo; omega
      have m2 : 13 * (p + 1) ≤ 14 * p := by omega
      have m3 : 17 * (q + 1) ≤ 18 * q := by omega
      have hprod : (13 * (p + 1)) * (17 * (q + 1)) ≤ (14 * p) * (18 * q) := Nat.mul_le_mul m2 m3
      linarith
    subst hp_eq11
    have hE6 : E = 6 := by have := hmod3_p (by decide); omega
    subst hE6
    have hq_lt21 : q < 21 := by omega
    have hq_cases : q = 13 ∨ q = 17 ∨ q = 19 := by
      interval_cases q
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact absurd hq (by decide)
    rcases hq_cases with rfl | rfl | rfl
    · exact hnodvd 7 h7_dvd_n (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 7 ∣ 13 + 1) _) _)
    · by_cases ha1_eq : a = 1
      · subst ha1_eq
        have hs3 : sigma 1 (3 ^ 1) = 4 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_m, hs3, hm_eq] at hbal
        have h1 : 6 * (4 * sigma 1 (7 ^ b) * (12 * 18)) < 6048 * 7 ^ b := by linarith
        have h2 : 6 * (2 * (3 ^ 1 * 7 ^ b) * (11 * 17) + 6) = 6732 * 7 ^ b + 36 := by ring
        omega
      · have h9_m : 9 ∣ m := by
          rw [hm_eq, show (9 : ℕ) = 3 ^ 2 by decide]
          exact (Nat.pow_dvd_pow 3 (by omega)).mul_right _
        have h9_lhs : 9 ∣ sigma 1 m * ((11 + 1) * (17 + 1)) :=
          dvd_mul_of_dvd_right (by decide : 9 ∣ (11 + 1) * (17 + 1)) _
        rw [hbal] at h9_lhs
        have h9_rhs : 9 ∣ 2 * m * (11 * 17) := (h9_m.mul_left 2).mul_right _
        have h9_6 : 9 ∣ 6 := (Nat.dvd_add_right h9_rhs).mp h9_lhs
        exact absurd h9_6 (by decide)
    · have ha_ge4 : 4 ≤ a := by
        by_contra! hle3
        have hs3_le : 27 * sigma 1 (3 ^ a) ≤ 40 * 3 ^ a := by
          interval_cases a <;> (rw [sigma_pp_val (by decide)]; decide)
        have hmul : (27 * sigma 1 (3 ^ a)) * (sigma 1 (7 ^ b) * 6) <
            (40 * 3 ^ a) * (7 ^ b * 7) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hs3_le) (Nat.mul_lt_mul_of_pos_left hr2_b (by positivity))
        rw [hsig_m, hm_eq] at hbal
        have h1 : 162 * (sigma 1 (3 ^ a) * sigma 1 (7 ^ b) * (12 * 20)) <
            280 * 240 * (3 ^ a * 7 ^ b) := by linarith
        have h2 : 162 * (2 * (3 ^ a * 7 ^ b) * (11 * 19) + 6) =
            67716 * (3 ^ a * 7 ^ b) + 972 := by ring
        omega
      have ha_ne4 : a ≠ 4 := fun h => by
        subst h
        have h11_sig : 11 ∣ sigma 1 (3 ^ 4) := by rw [sigma_pp_val (by decide)]; decide
        exact hnodvd 11 ⟨m * 19, by ring⟩ (by decide) (by rw [hsig_m]; exact (h11_sig.mul_right _).mul_right _)
      have ha5 : 5 ≤ a := by omega
      have hb_ne1 : b ≠ 1 := fun h => by
        subst h
        have hs7 : sigma 1 (7 ^ 1) = 8 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_m, hs7, hm_eq] at hbal
        have h1 : 2 * (sigma 1 (3 ^ a) * 8 * (12 * 20)) < 3 * 3 ^ a * 8 * 240 := by linarith
        have h2 : 2 * (2 * (3 ^ a * 7 ^ 1) * (11 * 19) + 6) = 5852 * 3 ^ a + 12 := by ring
        omega
      have hb_ne2 : b ≠ 2 := fun h => by
        subst h
        have h19_sig : 19 ∣ sigma 1 (7 ^ 2) := by rw [sigma_pp_val (by decide)]; decide
        exact hnodvd 19 ⟨m * 11, by ring⟩ (by decide) (by rw [hsig_m]; exact (h19_sig.mul_left _).mul_right _)
      have hb3 : 3 ≤ b := by omega
      have hdvd : 3 ^ 5 * 7 ^ 3 * 11 ^ 1 * 19 ^ 1 ∣ m * 11 * 19 := by
        rw [hm_eq, show 3 ^ a * 7 ^ b * 11 * 19 = 3 ^ a * 7 ^ b * 11 ^ 1 * 19 ^ 1 by ring]
        exact pow_dvd_four_prod ha5 hb3 le_rfl le_rfl
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_17419523]; decide)
      rw [sigma_17419523, hsig_n] at hex; omega
  · have hp_eq7 : p = 7 := by
      by_contra hne
      have hp13 : 13 ≤ p := by
        have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
        obtain ⟨k, hk⟩ := hpo; omega
      have hq17 : 17 ≤ q := by
        have h15 : q ≠ 15 := fun h => by subst h; exact absurd hq (by decide)
        obtain ⟨k, hk⟩ := hqo; omega
      have m2 : 13 * (p + 1) ≤ 14 * p := by omega
      have m3 : 17 * (q + 1) ≤ 18 * q := by omega
      have hprod : (13 * (p + 1)) * (17 * (q + 1)) ≤ (14 * p) * (18 * q) := Nat.mul_le_mul m2 m3
      linarith
    subst hp_eq7
    have hq_lt17 : q < 17 := by omega
    have hq_eq13 : q = 13 := by
      interval_cases q
      all_goals first | rfl | exact absurd hq (by decide) | omega
    subst hq_eq13
    exact (two_prime_tail_coprime_sigma (by omega) hep hpq hbal).2.2 (by decide)
  · have hp_eq7 : p = 7 := by
      by_contra hne
      have hp11 : 11 ≤ p := by
        have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
        obtain ⟨k, hk⟩ := hpo; omega
      have hq17 : 17 ≤ q := by
        have h15 : q ≠ 15 := fun h => by subst h; exact absurd hq (by decide)
        obtain ⟨k, hk⟩ := hqo; omega
      have m2 : 11 * (p + 1) ≤ 12 * p := by omega
      have m3 : 17 * (q + 1) ≤ 18 * q := by omega
      have hprod : (11 * (p + 1)) * (17 * (q + 1)) ≤ (12 * p) * (18 * q) := Nat.mul_le_mul m2 m3
      linarith
    subst hp_eq7
    have hq_lt13 : q < 13 := by omega
    have hq_eq11 : q = 11 := by
      interval_cases q
      all_goals first | rfl | exact absurd hq (by decide)
    subst hq_eq11
    have hE6 : E = 6 := by have := hmod3_q (by decide); omega
    subst hE6
    have ha_ge3 : 3 ≤ a := by
      by_contra! hle2
      have hs3_le : 9 * sigma 1 (3 ^ a) ≤ 13 * 3 ^ a := by
        interval_cases a <;> (rw [sigma_pp_val (by decide)]; decide)
      have hmul : (9 * sigma 1 (3 ^ a)) * (sigma 1 (13 ^ b) * 12) <
          (13 * 3 ^ a) * (13 ^ b * 13) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hs3_le) (Nat.mul_lt_mul_of_pos_left hr2_b (by positivity))
      rw [hsig_m, hm_eq] at hbal
      have h1 : 108 * (sigma 1 (3 ^ a) * sigma 1 (13 ^ b) * (8 * 12)) <
          169 * 96 * (3 ^ a * 13 ^ b) := by linarith
      have h2 : 108 * (2 * (3 ^ a * 13 ^ b) * (7 * 11) + 6) =
          16632 * (3 ^ a * 13 ^ b) + 648 := by ring
      omega
    have ha_ne4 : a ≠ 4 := fun h => by
      subst h
      have h11_sig : 11 ∣ sigma 1 (3 ^ 4) := by rw [sigma_pp_val (by decide)]; decide
      exact hnodvd 11 ⟨m * 7, by ring⟩ (by decide) (by rw [hsig_m]; exact (h11_sig.mul_right _).mul_right _)
    by_cases ha3 : a = 3
    · subst ha3
      by_cases hb1 : b = 1
      · subst hb1
        have hs3 : sigma 1 (3 ^ 3) = 40 := by rw [sigma_pp_val (by decide)]; decide
        have hs13 : sigma 1 (13 ^ 1) = 14 := by rw [sigma_pp_val (by decide)]; decide
        rw [hsig_m, hs3, hs13, hm_eq] at hbal
        omega
      · have hb2 : 2 ≤ b := by omega
        have hdvd : 3 ^ 3 * 13 ^ 2 * 7 ^ 1 * 11 ^ 1 ∣ m * 7 * 11 := by
          rw [hm_eq, show 3 ^ 3 * 13 ^ b * 7 * 11 = 3 ^ 3 * 13 ^ b * 7 ^ 1 * 11 ^ 1 by ring]
          exact pow_dvd_four_prod le_rfl hb2 le_rfl le_rfl
        have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_351351]; decide)
        rw [sigma_351351, hsig_n] at hex; omega
    · have ha5 : 5 ≤ a := by omega
      have hdvd : 3 ^ 5 * 13 ^ 1 * 7 ^ 1 * 11 ^ 1 ∣ m * 7 * 11 := by
        rw [hm_eq, show 3 ^ a * 13 ^ b * 7 * 11 = 3 ^ a * 13 ^ b * 7 ^ 1 * 11 ^ 1 by ring]
        exact pow_dvd_four_prod ha5 hb le_rfl le_rfl
      have hex := excess_mono_of_dvd hdvd hn_pos (by rw [sigma_243243]; decide)
      rw [sigma_243243, hsig_n] at hex; omega

/-- Every witness `(m, p, q, E)` of the two-prime-tail target has at least `3` distinct prime
factors in the core `m` (and hence at least `5` distinct prime factors in `n = m * p * q`). -/
theorem two_prime_tail_omega_m_ge_three {m p q E : ℕ} (hm : Odd m) (hp : p.Prime) (hq : q.Prime)
    (hE : 2 ≤ E) (hep : E < p) (hpq : p < q) (hcop : m.Coprime (p * q))
    (hbal : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E)
    (hgap : ∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E) :
    3 ≤ m.primeFactors.card := by
  have hm0 : m ≠ 0 := by obtain ⟨k, rfl⟩ := hm; omega
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hmod4 : E % 4 = 2 :=
    OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.odd_balance_mod_four hm hpo hqo hbal
  have ⟨hn_odd, hn_weird⟩ := two_prime_tail_weird hm hp hq hE hep hpq hcop hbal hgap
  have hn_pos : 0 < m * p * q := by obtain ⟨k, hk⟩ := hn_odd; omega
  have hcard_n := card_primeFactors_mul_two_primes hm0 hp hq hpq hcop
  have hn_ge4 := odd_weird_omega_ge_four hn_odd hn_weird
  have hm_ge2 : 2 ≤ m.primeFactors.card := by omega
  by_contra! hlt3
  have hcm2 : m.primeFactors.card = 2 := by omega
  obtain ⟨r1, r2, a, b, hr1, hr2, hr12, ha, hb, hpf_m, hm_eq⟩ := extract_two_primes hm0 hcm2
  have hr1_ge3 : 3 ≤ r1 := prime_ge_three_of_odd hm (by rw [hpf_m]; simp)
  have hr2_ge5 : 5 ≤ r2 := by
    have hro : Odd r2 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
    obtain ⟨k, hk⟩ := hro; omega
  have hcop_r12 : r1.Coprime r2 := (Nat.coprime_primes hr1 hr2).mpr hr12.ne
  have hsig_m : sigma 1 m = sigma 1 (r1 ^ a) * sigma 1 (r2 ^ b) := by
    rw [hm_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_r12.pow_left a).pow_right b)
  have hsig_n : sigma 1 (m * p * q) = 2 * (m * p * q) + E := by
    have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hsp : sigma 1 p = p + 1 := by
      have := sigma_one_apply_prime_pow hp (i := 1)
      simp [Finset.sum_range_succ] at this
      omega
    have hsq : sigma 1 q = q + 1 := by
      have := sigma_one_apply_prime_pow hq (i := 1)
      simp [Finset.sum_range_succ] at this
      omega
    rw [mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq, hsp, hsq, hbal]; ring
  have hne_r1p : r1 ≠ p := fun h => by
    subst h
    have hd : r1 ∣ m := by rw [hm_eq]; exact (dvd_pow_self r1 (by omega)).mul_right _
    have := Nat.dvd_gcd hd (dvd_mul_right r1 q)
    rw [hcop.gcd_eq_one] at this; exact hr1.not_dvd_one this
  have hne_r2p : r2 ≠ p := fun h => by
    subst h
    have hd : r2 ∣ m := by rw [hm_eq]; exact (dvd_pow_self r2 (by omega)).mul_left _
    have := Nat.dvd_gcd hd (dvd_mul_right r2 q)
    rw [hcop.gcd_eq_one] at this; exact hr2.not_dvd_one this
  have hne_r2q : r2 ≠ q := fun h => by
    subst h
    have hd : r2 ∣ m := by rw [hm_eq]; exact (dvd_pow_self r2 (by omega)).mul_left _
    have := Nat.dvd_gcd hd (dvd_mul_left r2 p)
    rw [hcop.gcd_eq_one] at this; exact hr2.not_dvd_one this
  have hab_n : 2 * (m * p * q) < sigma 1 (m * p * q) := by rw [hsig_n]; omega
  have h3_dvd_n : 3 ∣ m * p * q := by
    by_contra h3
    have := odd_abundant_not_three_omega_ge_seven hn_odd h3 hab_n
    omega
  have h3_cases : p = 3 ∨ r1 = 3 := by
    have hprime3 : Nat.Prime 3 := by decide
    rcases hprime3.dvd_mul.mp h3_dvd_n with hmp | hq3
    · rcases hprime3.dvd_mul.mp hmp with hm3 | hp3
      · rw [hm_eq] at hm3
        rcases hprime3.dvd_mul.mp hm3 with hr1_3 | hr2_3
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime3 hr1).mp (hprime3.dvd_of_dvd_pow hr1_3)).symm
        · have := (Nat.prime_dvd_prime_iff_eq hprime3 hr2).mp (hprime3.dvd_of_dvd_pow hr2_3)
          omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime3 hp).mp hp3).symm
    · have := (Nat.prime_dvd_prime_iff_eq hprime3 hq).mp hq3
      omega
  have hr1_b := sigma_prime_pow_mul_pred_lt hr1 a
  have hr2_b := sigma_prime_pow_mul_pred_lt hr2 b
  have hstrict_4 : 2 * (r1 - 1) * (r2 - 1) * p * q < r1 * r2 * (p + 1) * (q + 1) := by
    have hmul : (sigma 1 (r1 ^ a) * (r1 - 1)) * (sigma 1 (r2 ^ b) * (r2 - 1)) <
        (r1 ^ a * r1) * (r2 ^ b * r2) :=
      Nat.mul_lt_mul'' hr1_b hr2_b
    have hpos_pq : 0 < (p + 1) * (q + 1) := by positivity
    have h1 : sigma 1 m * ((p + 1) * (q + 1)) * ((r1 - 1) * (r2 - 1)) <
        m * (r1 * r2 * (p + 1) * (q + 1)) := by
      rw [hsig_m, hm_eq]
      have := Nat.mul_lt_mul_of_pos_right hmul hpos_pq
      linarith
    have h2 : 2 * m * (p * q) * ((r1 - 1) * (r2 - 1)) <
        m * (r1 * r2 * (p + 1) * (q + 1)) := by
      have : 2 * m * (p * q) < sigma 1 m * ((p + 1) * (q + 1)) := by omega
      have hpos_r : 0 < (r1 - 1) * (r2 - 1) :=
        Nat.mul_pos (by have := hr1.two_le; omega) (by have := hr2.two_le; omega)
      exact lt_trans (Nat.mul_lt_mul_of_pos_right this hpos_r) h1
    have h3 : m * (2 * (r1 - 1) * (r2 - 1) * p * q) < m * (r1 * r2 * (p + 1) * (q + 1)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  rcases h3_cases with rfl | rfl
  · exact two_prime_omega2_p3 hm hq hqo hE hep hpq hr1 hr2 hr12 ha hb hpf_m hm_eq hr1_ge3
      hne_r1p hne_r2q hsig_m hsig_n hn_pos hbal hr1_b hr2_b hstrict_4
  · have h3_dvd_m : 3 ∣ m := by rw [hm_eq]; exact (dvd_pow_self 3 (by omega)).mul_right _
    have h3_dvd_n' : 3 ∣ m * p * q := (h3_dvd_m.mul_right p).mul_right q
    have hp_ge5 : 5 ≤ p := by obtain ⟨k, hk⟩ := hpo; omega
    have hp_ne5 : p ≠ 5 := fun h => by
      subst h
      have hE2 : E = 2 := by omega
      subst hE2
      exact not_dvd_sigma_of_not_dvd_half hm hpo hqo hbal h3_dvd_n' (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 3 ∣ 5 + 1) _) _)
    have hp_ge7 : 7 ≤ p := by obtain ⟨k, hk⟩ := hpo; omega
    have hq_ge11 : 11 ≤ q := by
      have h9 : q ≠ 9 := fun h => by subst h; exact absurd hq (by decide)
      obtain ⟨k, hk⟩ := hqo; omega
    have hstrict_3 : 4 * (r2 - 1) * p * q < 3 * r2 * (p + 1) * (q + 1) := by linarith
    have hr2_le13 : r2 ≤ 13 := by
      by_contra! hgt
      have hr2_ge17 : 17 ≤ r2 := by
        have h15 : r2 ≠ 15 := fun h => by subst h; exact absurd hr2 (by decide)
        have hro : Odd r2 := Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors (by rw [hpf_m]; simp))
        obtain ⟨k, hk⟩ := hro; omega
      have m1 : 16 * r2 ≤ 17 * (r2 - 1) := by omega
      have m2 : 7 * (p + 1) ≤ 8 * p := by omega
      have m3 : 11 * (q + 1) ≤ 12 * q := by omega
      have hprod : (16 * r2) * (7 * (p + 1)) * (11 * (q + 1)) ≤
          (17 * (r2 - 1)) * (8 * p) * (12 * q) := Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3
      have h1 : 3696 * (r2 * (p + 1) * (q + 1)) ≤ 4896 * ((r2 - 1) * p * q) := by linarith
      have h2 : 4928 * ((r2 - 1) * p * q) < 3696 * (r2 * (p + 1) * (q + 1)) := by linarith
      omega
    have hr2_cases : r2 = 5 ∨ r2 = 7 ∨ r2 = 11 ∨ r2 = 13 := by
      interval_cases r2
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hr2 (by decide)
    rcases hr2_cases with rfl | hrest
    · exact two_prime_omega2_r2_5 hm hm0 hp hq hpo hqo hE hmod4 hep hpq hp_ge7 ha hb hm_eq
        hsig_m hsig_n hn_pos hbal hgap hr2_b hstrict_3
    · exact two_prime_omega2_r2_7_11_13 hm hp hq hpo hqo hE hmod4 hep hpq hp_ge7 hrest ha hb
        hm_eq hne_r2p hne_r2q hsig_m hsig_n hn_pos hbal hr1_b hr2_b hstrict_3

/- ### Part 6: Lossless reparameterized reduction (`H1`, `H2`, `two_prime_tail_criterion`, `main`) -/

private theorem recover_Dxy {m p q E : ℕ} (hm : 0 < m)
    (hdef : (∑ a ∈ m.divisors, a) < 2 * m) (hep : E < p) (hpq : p < q)
    (hbal : (∑ a ∈ m.divisors, a) * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E) :
    ∃ D x y : ℕ,
      let s := ∑ a ∈ m.divisors, a
      s + D = 2 * m ∧ 0 < D ∧ 0 < x ∧ x < y ∧
      x * y + D * E = s * (s + D) ∧ D ∣ s + x ∧ D ∣ s + y ∧
      (s + x) / D = p ∧ (s + y) / D = q := by
  let s := ∑ a ∈ m.divisors, a
  let D := 2 * m - s
  have hsD : s + D = 2 * m := by omega
  have hDpos : 0 < D := by omega
  have hs_pos : 1 ≤ s := by
    have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm.ne')
    omega
  have hDpq : D * (p * q) + E = s * (p + q + 1) := by
    have h1 : s * ((p + 1) * (q + 1)) = (s + D) * (p * q) + E := by rw [hsD]; exact hbal
    have h2 : s * ((p + 1) * (q + 1)) = s * (p * q) + s * (p + q + 1) := by ring
    have h3 : (s + D) * (p * q) = s * (p * q) + D * (p * q) := by ring
    omega
  have hDp_gt_s : s < D * p := by
    by_contra! hle
    have hmul : D * p * q ≤ s * q := Nat.mul_le_mul_right q hle
    have hsp : p ≤ s * p := Nat.le_mul_of_pos_left p hs_pos
    have : D * (p * q) = D * p * q := by ring
    have : s * (p + q + 1) = s * q + s * p + s := by ring
    omega
  have hDq_gt_Dp : D * p < D * q := Nat.mul_lt_mul_of_pos_left hpq hDpos
  let x := D * p - s
  let y := D * q - s
  have hsx : s + x = D * p := by omega
  have hsy : s + y = D * q := by omega
  refine ⟨D, x, y, hsD, hDpos, by omega, by omega, ?_, ⟨p, hsx⟩, ⟨q, hsy⟩, ?_, ?_⟩
  · have hxy_z : (x : ℤ) * y + (D : ℤ) * E = (s : ℤ) * (s + D) := by
      have hx_add : (x : ℤ) + s = (D : ℤ) * p := by exact_mod_cast (show x + s = D * p by omega)
      have hy_add : (y : ℤ) + s = (D : ℤ) * q := by exact_mod_cast (show y + s = D * q by omega)
      have hx_z : (x : ℤ) = (D : ℤ) * p - s := by linarith
      have hy_z : (y : ℤ) = (D : ℤ) * q - s := by linarith
      have hDpq_z : (D : ℤ) * ((p : ℤ) * q) + E = (s : ℤ) * (p + q + 1) := by exact_mod_cast hDpq
      rw [hx_z, hy_z]
      linear_combination (D : ℤ) * hDpq_z
    exact_mod_cast hxy_z
  · rw [hsx, Nat.mul_div_cancel_left p hDpos]
  · rw [hsy, Nat.mul_div_cancel_left q hDpos]

/-- Algebraic factorization recovery: any balanced deficient odd core `m` with primes `E < p < q`
and `σ(m) * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E` yields the exact `(D, x, y)` parameters
of `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2`. -/
def H1 : Prop :=
  ∀ m p q E : ℕ,
    let s := ∑ a ∈ m.divisors, a
    0 < m → s < 2 * m → E < p → p < q →
    s * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E →
    ∃ D x y : ℕ,
      s + D = 2 * m ∧ 0 < D ∧ 0 < x ∧ x < y ∧
      x * y + D * E = s * (s + D) ∧ D ∣ s + x ∧ D ∣ s + y ∧
      (s + x) / D = p ∧ (s + y) / D = q

/-- Constrained four-parameter target for two-prime-tail odd weird numbers, eliminating
`D, x, y` and embedding all newly proved unconditional structural invariants:
`3 ≤ ω(m)` (hence `5 ≤ ω(m * p * q)`), `3 ∤ m*p*q → 5 ≤ ω(m)`,
`E = 6 → (¬ 5 ∣ m ∧ (¬ 3 ∣ m → 13 ≤ ω(m)))`, `¬ p ∣ σ(m) ∧ ¬ q ∣ σ(m) ∧ ¬ p ∣ (q + 1)`,
`¬ IsSquare m → 8 ∣ 2 * (m * p * q) + E`, `2 * m * (E + 1)^2 < σ(m) * (E + 2)^2`,
and the universal 2-divisor gap obstruction. -/
def H2 : Prop :=
  ∃ m p q E : ℕ,
    let s := ∑ a ∈ m.divisors, a
    Odd m ∧ s < 2 * m ∧ p.Prime ∧ q.Prime ∧
    2 ≤ E ∧ E % 4 = 2 ∧ E < p ∧ p < q ∧ m.Coprime (p * q) ∧
    s * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E ∧
    3 ≤ m.primeFactors.card ∧
    (¬ 3 ∣ m * p * q → 5 ≤ m.primeFactors.card) ∧
    (E = 6 → ¬ 5 ∣ m ∧ (¬ 3 ∣ m → 13 ≤ m.primeFactors.card)) ∧
    ¬ p ∣ s ∧ ¬ q ∣ s ∧ ¬ p ∣ (q + 1) ∧
    (¬ IsSquare m → 8 ∣ 2 * (m * p * q) + E) ∧
    2 * m * (E + 1) ^ 2 < s * (E + 2) ^ 2 ∧
    (∀ d ∈ m.divisors, d < E → 2 * d ≠ E → ¬ (E - d) ∣ m) ∧
    (∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E)

/-- The reduction is lossless: `H2` is equivalent to `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2`. -/
theorem two_prime_tail_criterion :
    H2 ↔ OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2 := by
  constructor
  · rintro ⟨m, p, q, E, hm, hdef, hp, hq, hE, _, hep, hpq, hcop, hbal, _, _, _, _, _, _, _, _, _, hgap⟩
    have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
    obtain ⟨D, x, y, hsD, hDpos, hxpos, hxy_lt, hxy_eq, hdx, hdy, hp_eq, hq_eq⟩ :=
      recover_Dxy hm_pos hdef hep hpq hbal
    exact ⟨m, D, E, x, y, hm, hsD, hDpos, hxpos, hxy_lt, hxy_eq, hdx, hdy,
      hp_eq.symm ▸ hp, hq_eq.symm ▸ hq, hE, hp_eq.symm ▸ hep,
      hp_eq.symm ▸ hq_eq.symm ▸ hpq, hp_eq.symm ▸ hq_eq.symm ▸ hcop, hgap⟩
  · rintro ⟨m, D, E, x, y, hm, hsD, hDpos, hxpos, hxy_lt, hxy_eq, hdx, hdy, hp, hq, hE, hep, hpq, hcop, hgap⟩
    let s := ∑ a ∈ m.divisors, a
    let p := (s + x) / D
    let q := (s + y) / D
    have hDp : D * p = s + x := by simpa only [p, Nat.mul_comm D] using Nat.div_mul_cancel hdx
    have hDq : D * q = s + y := by simpa only [q, Nat.mul_comm D] using Nat.div_mul_cancel hdy
    have hbal : s * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E := by
      have h1 : (D : ℤ) ^ 2 * ((s : ℤ) * ((p + 1) * (q + 1))) =
          (D : ℤ) ^ 2 * (2 * (m : ℤ) * (p * q) + E) := by
        have hDp_z : (D : ℤ) * p = s + x := by exact_mod_cast hDp
        have hDq_z : (D : ℤ) * q = s + y := by exact_mod_cast hDq
        have hsD_z : (s : ℤ) + D = 2 * m := by exact_mod_cast hsD
        have hxy_z : (x : ℤ) * y + D * E = s * (s + D) := by exact_mod_cast hxy_eq
        have h2m : (2 : ℤ) * m = s + D := hsD_z.symm
        rw [h2m]
        have hdiff : (D : ℤ) ^ 2 * ((s : ℤ) * ((p + 1) * (q + 1))) -
            (D : ℤ) ^ 2 * ((s + D) * (p * q) + E) =
            (D : ℤ) * (-(D * p) * (D * q) + s * (D * p) + s * (D * q) + D * s - D * E) := by ring
        rw [hDp_z, hDq_z] at hdiff
        have hdiff2 : (D : ℤ) * (-(s + x) * (s + y) + s * (s + x) + s * (s + y) + D * s - D * E) =
            (D : ℤ) * (s * (s + D) - (x * y + D * E)) := by ring
        rw [hdiff2, hxy_z, sub_self, mul_zero] at hdiff
        linarith
      have hD_ne : (D : ℤ) ≠ 0 := by omega
      exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 hD_ne) h1
    have hbal_sig : sigma 1 m * ((p + 1) * (q + 1)) = 2 * m * (p * q) + E := by
      rwa [sigma_one_apply]
    have hm0 : m ≠ 0 := by obtain ⟨k, rfl⟩ := hm; omega
    have hpo : Odd p := hp.odd_of_ne_two (by omega)
    have hqo : Odd q := hq.odd_of_ne_two (by omega)
    have hmod4 := OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.odd_balance_mod_four hm hpo hqo hbal
    have hcop_s := two_prime_tail_coprime_sigma (by omega) hep hpq hbal_sig
    rw [sigma_one_apply] at hcop_s
    have hcard_n := card_primeFactors_mul_two_primes hm0 hp hq hpq hcop
    have ⟨hn_odd, hn_weird⟩ := two_prime_tail_weird hm hp hq hE hep hpq hcop hbal_sig hgap
    have hab_n : 2 * (m * p * q) < sigma 1 (m * p * q) := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hn_weird.1
    have hm_ge3 := two_prime_tail_omega_m_ge_three hm hp hq hE hep hpq hcop hbal_sig hgap
    have hnot3 : ¬ 3 ∣ m * p * q → 5 ≤ m.primeFactors.card := fun h3 => by
      have := odd_abundant_not_three_omega_ge_seven hn_odd h3 hab_n
      omega
    have hgap_obs := two_prime_tail_gap_obstructions hm0 hgap
    have hE6 : E = 6 → ¬ 5 ∣ m ∧ (¬ 3 ∣ m → 13 ≤ m.primeFactors.card) := fun h6 => by
      have h5m := hgap_obs.2 h6
      refine ⟨h5m, fun h3m => ?_⟩
      have h3n : ¬ 3 ∣ m * p * q := fun h => by
        have hprime3 : Nat.Prime 3 := by decide
        rcases hprime3.dvd_mul.mp h with hmp | hq3
        · rcases hprime3.dvd_mul.mp hmp with hm3 | hp3
          · exact h3m hm3
          · have := (Nat.prime_dvd_prime_iff_eq hprime3 hp).mp hp3; omega
        · have := (Nat.prime_dvd_prime_iff_eq hprime3 hq).mp hq3; omega
      have h5n : ¬ 5 ∣ m * p * q := fun h => by
        have hprime5 : Nat.Prime 5 := by decide
        rcases hprime5.dvd_mul.mp h with hmp | hq5
        · rcases hprime5.dvd_mul.mp hmp with hm5 | hp5
          · exact h5m hm5
          · have := (Nat.prime_dvd_prime_iff_eq hprime5 hp).mp hp5; omega
        · have := (Nat.prime_dvd_prime_iff_eq hprime5 hq).mp hq5; omega
      have := odd_abundant_coprime_30_omega_ge_fifteen hn_odd h3n h5n hab_n
      omega
    have hmod8 : ¬ IsSquare m → 8 ∣ 2 * (m * p * q) + E := fun hnsq =>
      non_square_mod_eight hm hnsq hpo hqo hbal_sig
    have hab_floor := OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.necessary_abundancy
      hbal (by omega) le_rfl hep hpq
    exact ⟨m, p, q, E, hm, by omega, hp, hq, hE, hmod4, hep, hpq, hcop, hbal,
      hm_ge3, hnot3, hE6, hcop_s.1, hcop_s.2.1, hcop_s.2.2, hmod8, hab_floor, hgap_obs.1, hgap⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H2 := by
  intro recover hit
  obtain ⟨m, p, q, E, hm, hdef, hp, hq, hE, _, hep, hpq, hcop, hbal, _, _, _, _, _, _, _, _, _, hgap⟩ := hit
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  obtain ⟨D, x, y, hsD, hDpos, hxpos, hxy_lt, hxy_eq, hdx, hdy, hp_eq, hq_eq⟩ :=
    recover m p q E hm_pos hdef hep hpq hbal
  exact ⟨m, D, E, x, y, hm, hsD, hDpos, hxpos, hxy_lt, hxy_eq, hdx, hdy,
    hp_eq.symm ▸ hp, hq_eq.symm ▸ hq, hE, hp_eq.symm ▸ hep,
    hp_eq.symm ▸ hq_eq.symm ▸ hpq, hp_eq.symm ▸ hq_eq.symm ▸ hcop, hgap⟩

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R1
