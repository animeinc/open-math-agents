import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Largest-prime-power cofactor reduction and unconditional omega >= 5 bound for odd almost-perfect squares

Credit: @animeinc.

Proves unconditionally (for arbitrary exponents and arbitrary magnitude) that every odd integer `t > 1`
satisfying `sigma 1 (t^2) + 1 = 2 * t^2` (hypothesis `H1` of `Erdos470.erdos_470.parts.i.R1`) obeys:
- `Nat.Coprime t (sigma 1 (t^2))`,
- `∀ d, d ∣ t^2 → sigma 1 d < 2 * d` (every divisor of `t^2` is strictly deficient),
- strict Euler inequality `2 * ∏ p ∈ t.primeFactors, (p - 1) < ∏ p ∈ t.primeFactors, p`,
- `7 ≤ t.primeFactors.card` whenever `¬ 3 ∣ t`,
- global mod-3 exponent law whenever `3 ∣ t` (`q % 3 = 1 → t.factorization q % 3 ≠ 1`,
  and existence of a prime `q % 3 = 1` with `t.factorization q % 3 = 2`),
- global small-divisor obstructions `¬ 105 ∣ t`, `¬ 195 ∣ t`, and `165 ∣ t → t.factorization 3 = 1`,
- `5 ≤ t.primeFactors.card` unconditionally, certified via a kernel-sound bounded box-subdivision
  checker (`checkBoxAP`, max depth 7, 385 total nodes) over all 105 surviving 4-prime supports.

Splitting `t = c * p^e` at its largest prime factor `p` yields a lossless reduction (`cofactor_criterion`)
of `OMA.R_Erdos470_erdos_470_parts_i_R1.H1` to:
- `H1`: geometric-series cofactor reconstruction for odd almost-perfect squares, and
- `H2`: existence of a constrained cofactor triple `(c, p, e)` obeying all structural bounds above.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Part 1: Basic arithmetic, coprimality, divisor deficiency, and mod-3 structure -/

private theorem odd_divisor {d n : ℕ} (hd : d ∣ n) (hn : Odd n) : Odd d :=
  Odd.of_dvd_nat hn hd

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

private theorem sigma_sq_prime_factor_product {t : ℕ} (ht : t ≠ 0) :
    sigma 1 (t ^ 2) = ∏ p ∈ t.primeFactors, sigma 1 (p ^ (2 * t.factorization p)) := by
  rw [sigma_prime_factor_product (pow_ne_zero 2 ht), Nat.primeFactors_pow t (by decide)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private def geomSum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, e + 1 => geomSum p e * p + 1

private theorem sigma_prime_step (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (e + 1)) = p * sigma 1 (p ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  simp [mul_comm, add_comm]

private theorem geomSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geomSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih =>
    rw [geomSum, ih, sigma_prime_step p e hp, mul_comm]

private theorem sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  rw [pow_succ] at hgeo
  omega

/-- Every almost-perfect square `t^2` is coprime to `σ(t^2)`. -/
theorem gcd_sigma_almost_perfect {t : ℕ} (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) :
    Nat.Coprime t (sigma 1 (t ^ 2)) := by
  have hsq : Nat.Coprime (sigma 1 (t ^ 2)) (t ^ 2) := by
    refine Nat.coprime_of_dvd' fun p _ hps hpt => ?_
    have h2t : p ∣ 2 * t ^ 2 := dvd_mul_of_dvd_right hpt 2
    exact (Nat.dvd_add_right hps).mp (hbal ▸ h2t)
  exact (hsq.symm).coprime_dvd_left ⟨t, by ring⟩

private theorem prime_not_dvd_sigma_sq_factor {t p q : ℕ} (ht : t ≠ 0)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) (hp : p ∈ t.primeFactors) (hq : q ∈ t.primeFactors) :
    ¬ (p ∣ sigma 1 (q ^ (2 * t.factorization q))) := by
  have hcop := gcd_sigma_almost_perfect hbal
  intro hdiv
  have hdiv_sig : p ∣ sigma 1 (t ^ 2) := by
    rw [sigma_sq_prime_factor_product ht]
    exact hdiv.trans (Finset.dvd_prod_of_mem _ hq)
  have hp_one : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv_sig
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have := Nat.le_of_dvd Nat.one_pos hp_one
  omega

private theorem abundancyIndex_lt_two_iff {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex < 2 ↔ sigma 1 n < 2 * n := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

/-- Every divisor of an almost-perfect square `t^2` (including `t^2` itself) is strictly deficient. -/
theorem all_divisors_deficient {t : ℕ} (ht : 1 < t) (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2)
    {d : ℕ} (hd : d ∣ t ^ 2) : sigma 1 d < 2 * d := by
  have ht2_pos : 0 < t ^ 2 := by have : 1 ≤ t := ht.le; nlinarith
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd ht2_pos
  have hlt : (t ^ 2).abundancyIndex < 2 := (abundancyIndex_lt_two_iff ht2_pos).mpr (by omega)
  exact (abundancyIndex_lt_two_iff hd_pos).mp
    ((Nat.abundancyIndex_le_of_dvd ht2_pos.ne' hd).trans_lt hlt)

private theorem not_dvd_sq_of_abundant {t d : ℕ} (ht : 1 < t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) (hab : 2 * d ≤ sigma 1 d) : ¬ (d ∣ t ^ 2) :=
  fun hd => absurd (all_divisors_deficient ht hbal hd) (by omega)

private theorem sigma_prime_pow_dvd_of_dvd {p a e : ℕ} (hp : p.Prime) (hdvd : a + 1 ∣ e + 1) :
    sigma 1 (p ^ a) ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, hk⟩ := hdvd
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
  have ha : (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) + 1 = p ^ (a + 1) := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (a + 1)
  have he : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  have hgeom_all : ∀ m : ℕ, p ^ (a + 1) - 1 ∣ (p ^ (a + 1)) ^ m - 1 := by
    have hpow1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hm1 : 1 ≤ (p ^ (a + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
      have hid : (p ^ (a + 1)) ^ (m + 1) - 1 =
          p ^ (a + 1) * ((p ^ (a + 1)) ^ m - 1) + (p ^ (a + 1) - 1) := by
        rw [pow_succ']
        zify [hpow1, hm1, show 1 ≤ p ^ (a + 1) * (p ^ (a + 1)) ^ m by nlinarith]
        ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ihm _) dvd_rfl
  have hgeom : p ^ (a + 1) - 1 ∣ (p ^ (a + 1)) ^ k - 1 := hgeom_all k
  have hpow : (p ^ (a + 1)) ^ k = p ^ (e + 1) := by rw [← pow_mul, ← hk]
  rw [hpow] at hgeom
  have ha' : (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) = p ^ (a + 1) - 1 := by omega
  have he' : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) = p ^ (e + 1) - 1 := by omega
  rw [← ha', ← he'] at hgeom
  exact (Nat.mul_dvd_mul_iff_right hpm1).mp hgeom

private theorem sigma_prime_pow_mod_three {q e : ℕ} (hq : q.Prime) :
    (sigma 1 (q ^ e) : ZMod 3) =
      if q % 3 = 0 then 1
      else if q % 3 = 1 then ((e + 1 : ℕ) : ZMod 3)
      else if e % 2 = 0 then 1 else 0 := by
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sum]
  have hqmod : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := by simp
  by_cases h0 : q % 3 = 0
  · rw [if_pos h0]
    have hq0 : (q : ZMod 3) = 0 := hqmod.trans (by simp [h0])
    rw [Finset.sum_range_succ']
    simp [hq0]
  · by_cases h1 : q % 3 = 1
    · rw [if_neg h0, if_pos h1]
      have hq1 : (q : ZMod 3) = 1 := hqmod.trans (by simp [h1])
      simp [hq1]
    · have h2 : q % 3 = 2 := by omega
      rw [if_neg h0, if_neg h1]
      have hq2 : (q : ZMod 3) = 2 := hqmod.trans (by simp [h2])
      induction e with
      | zero => simp
      | succ e ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hpow : (q : ZMod 3) ^ (e + 1) = if (e + 1) % 2 = 0 then 1 else 2 := by
          rw [hq2]
          rcases Nat.even_or_odd (e + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [if_pos (by omega), show e + 1 = 2 * k by omega, pow_mul]
            simp [show (2 : ZMod 3) ^ 2 = 1 by decide]
          · rw [if_neg (by omega), hk, pow_succ, pow_mul]
            simp [show (2 : ZMod 3) ^ 2 = 1 by decide]
        rw [hpow]
        by_cases he : e % 2 = 0
        · rw [if_pos he, if_neg (by omega), if_neg (by omega)]; decide
        · rw [if_neg he, if_pos (by omega), if_pos (by omega)]; decide

/-- Global mod-3 exponent law for odd almost-perfect squares divisible by `3`:
every prime `q ≡ 1 (mod 3)` dividing `t` satisfies `v_q(t) % 3 ≠ 1` (hence `2 ≤ v_q(t)`, so `q^4 ∣ t^2`),
and at least one prime `q ≡ 1 (mod 3)` divides `t` with `v_q(t) % 3 = 2`. -/
theorem mod_three_structure {t : ℕ} (ht : 1 < t) (h3 : 3 ∣ t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) :
    (∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1) ∧
    ∃ q ∈ t.primeFactors, q % 3 = 1 ∧ t.factorization q % 3 = 2 := by
  have ht0 : t ≠ 0 := by omega
  have h3mem : 3 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, ht0⟩
  have hpart1 : ∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1 := by
    intro q hq hq1 he1
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hsig2 : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_apply_prime_pow hqp]; simp [Finset.sum_range_succ]; ring
    obtain ⟨u, hu⟩ : ∃ u, q = 3 * u + 1 := ⟨q / 3, by omega⟩
    have hd3 : 3 ∣ q ^ 2 + q + 1 := ⟨3 * u ^ 2 + 3 * u + 1, by rw [hu]; ring⟩
    apply prime_not_dvd_sigma_sq_factor ht0 hbal h3mem hq
    exact (hsig2 ▸ hd3).trans
      (sigma_prime_pow_dvd_of_dvd hqp ⟨(2 * t.factorization q + 1) / 3, by omega⟩)
  refine ⟨hpart1, ?_⟩
  have hsig_mod3 : (sigma 1 (t ^ 2) : ZMod 3) = 2 := by
    obtain ⟨k, rfl⟩ := h3
    have hcast : ((sigma 1 ((3 * k) ^ 2) + 1 : ℕ) : ZMod 3) = ((2 * (3 * k) ^ 2 : ℕ) : ZMod 3) :=
      congrArg (fun x : ℕ => (x : ZMod 3)) hbal
    push_cast at hcast
    have h3z : (3 : ZMod 3) = 0 := by decide
    simp only [h3z, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hcast
    have hadd : (sigma 1 ((3 * k) ^ 2) : ZMod 3) + 1 = 0 := hcast
    have h12 : (1 : ZMod 3) + 2 = 0 := by decide
    calc (sigma 1 ((3 * k) ^ 2) : ZMod 3)
        = (sigma 1 ((3 * k) ^ 2) : ZMod 3) + ((1 : ZMod 3) + 2) := by rw [h12, add_zero]
      _ = ((sigma 1 ((3 * k) ^ 2) : ZMod 3) + 1) + 2 := by rw [add_assoc]
      _ = 0 + 2 := by rw [hadd]
      _ = 2 := zero_add 2
  rw [sigma_sq_prime_factor_product ht0, Nat.cast_prod] at hsig_mod3
  let S := t.primeFactors.filter (fun q => q % 3 = 1 ∧ t.factorization q % 3 = 2)
  have hterm : ∀ q ∈ t.primeFactors, (sigma 1 (q ^ (2 * t.factorization q)) : ZMod 3) =
      if q % 3 = 1 ∧ t.factorization q % 3 = 2 then 2 else 1 := by
    intro q hq
    rw [sigma_prime_pow_mod_three (Nat.prime_of_mem_primeFactors hq)]
    by_cases h0 : q % 3 = 0
    · simp [h0]
    · by_cases h1 : q % 3 = 1
      · have hne1 := hpart1 q hq h1
        have hcases : t.factorization q % 3 = 0 ∨ t.factorization q % 3 = 2 := by omega
        rcases hcases with he0 | he2
        · rw [if_neg h0, if_pos h1, if_neg (by omega)]
          have : ((2 * t.factorization q + 1 : ℕ) : ZMod 3) = (((2 * t.factorization q + 1) % 3 : ℕ) : ZMod 3) := by simp
          rw [this, show (2 * t.factorization q + 1) % 3 = 1 by omega]; rfl
        · rw [if_neg h0, if_pos h1, if_pos ⟨h1, he2⟩]
          have : ((2 * t.factorization q + 1 : ℕ) : ZMod 3) = (((2 * t.factorization q + 1) % 3 : ℕ) : ZMod 3) := by simp
          rw [this, show (2 * t.factorization q + 1) % 3 = 2 by omega]; rfl
      · simp [h0, h1]
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite] at hsig_mod3
  simp only [Finset.prod_const, one_pow, mul_one] at hsig_mod3
  change (2 : ZMod 3) ^ S.card = 2 at hsig_mod3
  have hne : S.Nonempty := by
    by_contra hempty
    have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    rw [h0, pow_zero] at hsig_mod3
    exact (by decide : (1 : ZMod 3) ≠ 2) hsig_mod3
  obtain ⟨q, hqS⟩ := hne
  obtain ⟨hq, hq1, he2⟩ := Finset.mem_filter.mp hqS
  exact ⟨q, hq, hq1, he2⟩

/- ### Part 2: Strict Euler bound and `¬ 3 ∣ t → 7 ≤ t.primeFactors.card` -/

/-- Every odd almost-perfect square `t^2 > 1` satisfies the strict Euler inequality
`2 * ∏ p ∈ t.primeFactors, (p - 1) < ∏ p ∈ t.primeFactors, p`. -/
theorem euler_prod_strict_bound {t : ℕ} (ht : 1 < t) (ho : Odd t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) :
    2 * (∏ p ∈ t.primeFactors, (p - 1)) < ∏ p ∈ t.primeFactors, p := by
  have ht0 : t ≠ 0 := by omega
  have hne : t.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, ht0⟩⟩
  have hfac : ∏ p ∈ t.primeFactors, p ^ (2 * t.factorization p) = t ^ 2 := by
    have h0 := Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 ht0)
    simp only [Finsupp.prod, Nat.support_factorization] at h0
    rw [Nat.primeFactors_pow t (by decide)] at h0
    rw [← h0]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hprod_lt : sigma 1 (t ^ 2) * (∏ p ∈ t.primeFactors, (p - 1)) <
      t ^ 2 * (∏ p ∈ t.primeFactors, p) := by
    rw [sigma_sq_prime_factor_product ht0, ← hfac, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_lt_prod_of_nonempty
      (fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpos : 0 < sigma 1 (p ^ (2 * t.factorization p)) := by
          have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
            (Nat.one_mem_divisors.mpr (pow_ne_zero (2 * t.factorization p) hpp.ne_zero))
          rw [← sigma_one_apply] at this; omega
        have := hpp.two_le
        exact Nat.mul_pos hpos (by omega))
      (fun p hp => sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) (2 * t.factorization p))
      hne
  have hD_lt_N : (∏ p ∈ t.primeFactors, (p - 1)) < ∏ p ∈ t.primeFactors, p :=
    Finset.prod_lt_prod_of_nonempty
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
      hne
  have hN_le_t : (∏ p ∈ t.primeFactors, p) ≤ t := by
    have hdvd : (∏ p ∈ t.primeFactors, p) ∣ t := by
      have ht_fac : ∏ p ∈ t.primeFactors, p ^ t.factorization p = t := by
        simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ht0
      conv_rhs => rw [← ht_fac]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ t.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ht0 (Nat.dvd_of_mem_primeFactors hp)
      simpa using pow_dvd_pow p hpos
    exact Nat.le_of_dvd (by omega) hdvd
  have hN_odd : Odd (∏ p ∈ t.primeFactors, p) := by
    refine Finset.prod_induction (p := Odd) _ (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => ?_
    exact odd_divisor (Nat.dvd_of_mem_primeFactors hp) ho
  set N := ∏ p ∈ t.primeFactors, p
  set D := ∏ p ∈ t.primeFactors, (p - 1)
  by_contra! hle
  have hne_eq : N ≠ 2 * D := by obtain ⟨k, hk⟩ := hN_odd; omega
  have hN1 : N + 1 ≤ 2 * D := by omega
  have hmul : t ^ 2 * (N + 1) ≤ t ^ 2 * (2 * D) := Nat.mul_le_mul_left (t ^ 2) hN1
  have hstep : 2 * t ^ 2 * D = sigma 1 (t ^ 2) * D + D := by
    calc 2 * t ^ 2 * D = (sigma 1 (t ^ 2) + 1) * D := by rw [hbal]
      _ = sigma 1 (t ^ 2) * D + D := by ring
  have ht_lt_sq : t < t ^ 2 := by nlinarith
  have : t ^ 2 * N + t ^ 2 ≤ t ^ 2 * (N + 1) := by ring_nf; omega
  have : t ^ 2 * (2 * D) = 2 * t ^ 2 * D := by ring
  omega

private theorem ratio_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private theorem list_prod_ratio_le :
    ∀ {l m : List ℕ}, l.length = m.length →
      (∀ x ∈ l, 2 ≤ x) → (∀ y ∈ m, 2 ≤ y) →
      (List.Forall₂ (· ≥ ·) l m) →
      l.prod * (m.map (· - 1)).prod ≤ m.prod * (l.map (· - 1)).prod
  | [], [], _, _, _, _ => by simp
  | a :: ls, b :: ms, hlen, hl, hm, hrel => by
    simp only [List.forall₂_cons] at hrel
    have ha : 2 ≤ a := hl a (by simp)
    have hb : 2 ≤ b := hm b (by simp)
    have h1 : a * (b - 1) ≤ b * (a - 1) := ratio_mono hb hrel.1
    have ih := list_prod_ratio_le (by simpa using hlen)
      (fun x hx => hl x (by simp [hx])) (fun y hy => hm y (by simp [hy])) hrel.2
    simp only [List.prod_cons, List.map_cons]
    calc (a * ls.prod) * ((b - 1) * (ms.map (· - 1)).prod)
        = (a * (b - 1)) * (ls.prod * (ms.map (· - 1)).prod) := by ring
      _ ≤ (b * (a - 1)) * (ms.prod * (ls.map (· - 1)).prod) := Nat.mul_le_mul h1 ih
      _ = (b * ms.prod) * ((a - 1) * (ls.map (· - 1)).prod) := by ring

private theorem ratio_contra {l m : List ℕ}
    (heuler : 2 * (l.map (· - 1)).prod < l.prod)
    (hle : l.prod * (m.map (· - 1)).prod ≤ m.prod * (l.map (· - 1)).prod)
    (hm_le : m.prod ≤ 2 * (m.map (· - 1)).prod)
    (hm_pos : 0 < (m.map (· - 1)).prod) : False := by
  have h1 : 2 * (l.map (· - 1)).prod * (m.map (· - 1)).prod < l.prod * (m.map (· - 1)).prod :=
    Nat.mul_lt_mul_of_pos_right heuler hm_pos
  have h2 : m.prod * (l.map (· - 1)).prod ≤ 2 * (m.map (· - 1)).prod * (l.map (· - 1)).prod :=
    Nat.mul_le_mul_right _ hm_le
  have h3 : 2 * (l.map (· - 1)).prod * (m.map (· - 1)).prod =
      2 * (m.map (· - 1)).prod * (l.map (· - 1)).prod := by ring
  omega

private theorem prime_ge_next {a b : ℕ} (hb : b.Prime) (hbo : Odd b) (hab : a < b) :
    (a = 5 → 7 ≤ b) ∧ (a = 7 → 11 ≤ b) ∧ (a = 11 → 13 ≤ b) ∧
    (a = 13 → 17 ≤ b) ∧ (a = 17 → 19 ≤ b) ∧ (a = 3 → 5 ≤ b) := by
  have hbo' := Nat.odd_iff.mp hbo
  have hne9 : b ≠ 9 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 9) hb
  have hne15 : b ≠ 15 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 15) hb
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega, fun h => by omega⟩

private theorem sort_primeFactors_props {n : ℕ} (hn : Odd n) :
    let l := n.primeFactors.sort (· ≤ ·)
    l.length = n.primeFactors.card ∧
    l.Pairwise (· < ·) ∧
    (∀ p ∈ l, p.Prime ∧ Odd p ∧ p ∣ n) ∧
    l.prod = ∏ p ∈ n.primeFactors, p ∧
    (l.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
  intro l
  have hlen : l.length = n.primeFactors.card := Finset.length_sort _
  have hle : l.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hlt : l.Pairwise (· < ·) := by
    have := List.pairwise_and_iff.mpr ⟨hle, hnd⟩
    exact this.imp fun {a b} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hmem : ∀ p, p ∈ l ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  have hprops : ∀ p ∈ l, p.Prime ∧ Odd p ∧ p ∣ n := by
    intro p hp
    rw [hmem] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,
           odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn,
           Nat.dvd_of_mem_primeFactors hp⟩
  have hprod1 : l.prod = ∏ p ∈ n.primeFactors, p := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]; simp
  have hprod2 : (l.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  exact ⟨hlen, hlt, hprops, hprod1, hprod2⟩

/-- Any odd almost-perfect square `t^2 > 1` not divisible by `3` has at least `7` distinct prime factors. -/
theorem almost_perfect_not_three_omega_ge_seven {t : ℕ} (ht : 1 < t) (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) : 7 ≤ t.primeFactors.card := by
  have heuler := euler_prod_strict_bound ht ho hbal
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props ho
  set l := t.primeFactors.sort (· ≤ ·)
  rw [← hprod1, ← hprod2] at heuler
  have hge5 : ∀ p ∈ l, 5 ≤ p := by
    intro p hp
    obtain ⟨hp_prime, hp_odd, hp_dvd⟩ := hprops p hp
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ hp_dvd)
    have h2 := hp_prime.two_le
    have hpo := Nat.odd_iff.mp hp_odd
    omega
  have hstep : ∀ {a b : ℕ}, b ∈ l → a < b →
      (a = 5 → 7 ≤ b) ∧ (a = 7 → 11 ≤ b) ∧ (a = 11 → 13 ≤ b) ∧
      (a = 13 → 17 ≤ b) ∧ (a = 17 → 19 ≤ b) := by
    intro a b hb hab
    obtain ⟨hp, hop, _⟩ := hprops b hb
    have h := prime_ge_next hp hop hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  by_contra! hsmall
  have hlen6 : l.length ≤ 6 := by omega
  match hl : l with
  | [] => simp at heuler
  | [p0] =>
    have h0 := hge5 p0 (by simp)
    simp at heuler; omega
  | [p0, p1] =>
    have h0 := hge5 p0 (by simp)
    have h01 : p0 < p1 := by simp at hlt; exact hlt
    have h1 : 7 ≤ p1 := (hstep (by simp) (by omega : 5 < p1)).1 rfl
    have hle := list_prod_ratio_le (l := [p0, p1]) (m := [5, 7]) rfl
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
      (by decide) (by simp [h0, h1])
    exact ratio_contra heuler hle (by decide) (by decide)
  | [p0, p1, p2] =>
    have h0 := hge5 p0 (by simp)
    simp at hlt
    have h1 : 7 ≤ p1 := (hstep (by simp) (by omega : 5 < p1)).1 rfl
    have h2 : 11 ≤ p2 := (hstep (by simp) (by omega : 7 < p2)).2.1 rfl
    have hle := list_prod_ratio_le (l := [p0, p1, p2]) (m := [5, 7, 11]) rfl
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
      (by decide) (by simp [h0, h1, h2])
    exact ratio_contra heuler hle (by decide) (by decide)
  | [p0, p1, p2, p3] =>
    have h0 := hge5 p0 (by simp)
    simp at hlt
    have h1 : 7 ≤ p1 := (hstep (by simp) (by omega : 5 < p1)).1 rfl
    have h2 : 11 ≤ p2 := (hstep (by simp) (by omega : 7 < p2)).2.1 rfl
    have h3' : 13 ≤ p3 := (hstep (by simp) (by omega : 11 < p3)).2.2.1 rfl
    have hle := list_prod_ratio_le (l := [p0, p1, p2, p3]) (m := [5, 7, 11, 13]) rfl
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (by decide) (by simp [h0, h1, h2, h3'])
    exact ratio_contra heuler hle (by decide) (by decide)
  | [p0, p1, p2, p3, p4] =>
    have h0 := hge5 p0 (by simp)
    simp at hlt
    have h1 : 7 ≤ p1 := (hstep (by simp) (by omega : 5 < p1)).1 rfl
    have h2 : 11 ≤ p2 := (hstep (by simp) (by omega : 7 < p2)).2.1 rfl
    have h3' : 13 ≤ p3 := (hstep (by simp) (by omega : 11 < p3)).2.2.1 rfl
    have h4 : 17 ≤ p4 := (hstep (by simp) (by omega : 13 < p4)).2.2.2.1 rfl
    have hle := list_prod_ratio_le (l := [p0, p1, p2, p3, p4]) (m := [5, 7, 11, 13, 17]) rfl
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) (by simp [h0, h1, h2, h3', h4])
    exact ratio_contra heuler hle (by decide) (by decide)
  | [p0, p1, p2, p3, p4, p5] =>
    have h0 := hge5 p0 (by simp)
    simp at hlt
    have h1 : 7 ≤ p1 := (hstep (by simp) (by omega : 5 < p1)).1 rfl
    have h2 : 11 ≤ p2 := (hstep (by simp) (by omega : 7 < p2)).2.1 rfl
    have h3' : 13 ≤ p3 := (hstep (by simp) (by omega : 11 < p3)).2.2.1 rfl
    have h4 : 17 ≤ p4 := (hstep (by simp) (by omega : 13 < p4)).2.2.2.1 rfl
    have h5 : 19 ≤ p5 := (hstep (by simp) (by omega : 17 < p5)).2.2.2.2 rfl
    have hle := list_prod_ratio_le (l := [p0, p1, p2, p3, p4, p5]) (m := [5, 7, 11, 13, 17, 19]) rfl
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) (by simp [h0, h1, h2, h3', h4, h5])
    exact ratio_contra heuler hle (by decide) (by decide)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen6; omega

/- ### Part 3: Global small-divisor obstructions (`105`, `165`, `195`) -/

private theorem sigma_triple {p0 p1 p2 a0 a1 a2 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    sigma 1 (p0 ^ a0 * p1 ^ a1 * p2 ^ a2) = geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 := by
  have c01 : Nat.Coprime (p0 ^ a0) (p1 ^ a1) := ((Nat.coprime_primes hp0 hp1).mpr h01).pow a0 a1
  have c02 : Nat.Coprime (p0 ^ a0) (p2 ^ a2) := ((Nat.coprime_primes hp0 hp2).mpr h02).pow a0 a2
  have c12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) := ((Nat.coprime_primes hp1 hp2).mpr h12).pow a1 a2
  rw [isMultiplicative_sigma.map_mul_of_coprime (c02.mul_left c12),
      isMultiplicative_sigma.map_mul_of_coprime c01,
      ← geomSum_eq_sigma hp0, ← geomSum_eq_sigma hp1, ← geomSum_eq_sigma hp2]

private theorem sigma_quad {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    sigma 1 (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) =
      geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 := by
  have c03 : Nat.Coprime (p0 ^ a0) (p3 ^ a3) := ((Nat.coprime_primes hp0 hp3).mpr h03).pow a0 a3
  have c13 : Nat.Coprime (p1 ^ a1) (p3 ^ a3) := ((Nat.coprime_primes hp1 hp3).mpr h13).pow a1 a3
  have c23 : Nat.Coprime (p2 ^ a2) (p3 ^ a3) := ((Nat.coprime_primes hp2 hp3).mpr h23).pow a2 a3
  rw [isMultiplicative_sigma.map_mul_of_coprime ((c03.mul_left c13).mul_left c23),
      sigma_triple hp0 hp1 hp2 h01 h02 h12, ← geomSum_eq_sigma hp3]

private theorem coprime_triple_fourth {p0 p1 p2 p3 a0 a1 a2 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h03 : p0 ≠ p3) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    Nat.Coprime (p0 ^ a0 * p1 ^ a1 * p2 ^ a2) p3 :=
  ((((Nat.coprime_primes hp0 hp3).mpr h03).pow_left a0).mul_left
    (((Nat.coprime_primes hp1 hp3).mpr h13).pow_left a1)).mul_left
    (((Nat.coprime_primes hp2 hp3).mpr h23).pow_left a2)

/-- No odd almost-perfect square `t^2 > 1` is divisible by `105` (since `11025 = 3^2*5^2*7^2` is abundant). -/
theorem almost_perfect_not_dvd_105 {t : ℕ} (ht : 1 < t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) : ¬ (105 ∣ t) := by
  intro h105
  have h11025 : 11025 ∣ t ^ 2 := by
    have : 105 ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd h105 2
    simpa [show (105 ^ 2 : ℕ) = 11025 by decide] using this
  have hsig : sigma 1 11025 = 22971 := by
    have h := sigma_triple Nat.prime_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (a0 := 2) (a1 := 2) (a2 := 2)
    rw [show (3 ^ 2 * 5 ^ 2 * 7 ^ 2 : ℕ) = 11025 by decide] at h
    rw [h]; decide
  exact not_dvd_sq_of_abundant ht hbal (by omega) h11025

/-- If `165 ∣ t` for an odd almost-perfect square `t^2 > 1`, then `t.factorization 3 = 1`. -/
theorem almost_perfect_165_forces_v3_eq_one {t : ℕ} (ht : 1 < t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) (h165 : 165 ∣ t) : t.factorization 3 = 1 := by
  have ht0 : t ≠ 0 := by omega
  have h3 : 3 ∣ t := (by decide : 3 ∣ 165).trans h165
  have h5 : 5 ∣ t := (by decide : 5 ∣ 165).trans h165
  have h11 : 11 ∣ t := (by decide : 11 ∣ 165).trans h165
  have h3pos : 1 ≤ t.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ht0 h3
  by_contra hne1
  have h3ge2 : 2 ≤ t.factorization 3 := by omega
  have h9 : 9 ∣ t := by
    simpa using (Nat.prime_three.pow_dvd_iff_le_factorization ht0).mpr h3ge2
  have h495 : 495 ∣ t :=
    (by decide : Nat.Coprime 45 11).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5) h11
  have h245025 : 245025 ∣ t ^ 2 := by
    have : 495 ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd h495 2
    simpa [show (495 ^ 2 : ℕ) = 245025 by decide] using this
  have hsig : sigma 1 245025 = 498883 := by
    have h := sigma_triple Nat.prime_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 11)
      (by decide) (by decide) (by decide) (a0 := 4) (a1 := 2) (a2 := 2)
    rw [show (3 ^ 4 * 5 ^ 2 * 11 ^ 2 : ℕ) = 245025 by decide] at h
    rw [h]; decide
  exact not_dvd_sq_of_abundant ht hbal (by omega) h245025

/-- No odd almost-perfect square `t^2 > 1` is divisible by `195`: `13 ∣ σ(3^2)` forces `9 ∣ t`,
so `3^4 * 5^2 * 13^2 = 342225 ∣ t^2`, which is abundant. -/
theorem almost_perfect_not_dvd_195 {t : ℕ} (ht : 1 < t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) : ¬ (195 ∣ t) := by
  intro h195
  have ht0 : t ≠ 0 := by omega
  have h3 : 3 ∣ t := (by decide : 3 ∣ 195).trans h195
  have h5 : 5 ∣ t := (by decide : 5 ∣ 195).trans h195
  have h13 : 13 ∣ t := (by decide : 13 ∣ 195).trans h195
  have h3mem : 3 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, ht0⟩
  have h13mem : 13 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, ht0⟩
  have h3pos : 1 ≤ t.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ht0 h3
  have h3ne1 : t.factorization 3 ≠ 1 := by
    intro h1
    apply prime_not_dvd_sigma_sq_factor ht0 hbal h13mem h3mem
    rw [h1]; decide
  have h3ge2 : 2 ≤ t.factorization 3 := by omega
  have h9 : 9 ∣ t := by
    simpa using (Nat.prime_three.pow_dvd_iff_le_factorization ht0).mpr h3ge2
  have h585 : 585 ∣ t :=
    (by decide : Nat.Coprime 45 13).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5) h13
  have h342225 : 342225 ∣ t ^ 2 := by
    have : 585 ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd h585 2
    simpa [show (585 ^ 2 : ℕ) = 342225 by decide] using this
  have hsig : sigma 1 342225 = 686433 := by
    have h := sigma_triple Nat.prime_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 13)
      (by decide) (by decide) (by decide) (a0 := 4) (a1 := 2) (a2 := 2)
    rw [show (3 ^ 4 * 5 ^ 2 * 13 ^ 2 : ℕ) = 342225 by decide] at h
    rw [h]; decide
  exact not_dvd_sq_of_abundant ht hbal (by omega) h342225

/- ### Part 4: Prime-power divisibility and cofactor upper bound -/

/-- For an odd prime power factor `t^2 = b * p^k` (`k ≥ 2`, `p` odd prime coprime to `b`),
we have `p ≤ σ(b)`, `(2*b - σ(b)) * p < 2*b`, and `p^k ∣ σ(b) + 1 - p`. -/
theorem prime_power_cofactor_bounds {b p k : ℕ} (hp : p.Prime) (hpo : Odd p) (hcop : b.Coprime p)
    (hk : 2 ≤ k) (hb_def : sigma 1 b < 2 * b)
    (hbal : sigma 1 (b * p ^ k) + 1 = 2 * (b * p ^ k)) :
    p ≤ sigma 1 b ∧ (2 * b - sigma 1 b) * p < 2 * b ∧ p ^ k ∣ sigma 1 b + 1 - p := by
  have hsig_mul : sigma 1 (b * p ^ k) = sigma 1 b * sigma 1 (p ^ k) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right k)
  have hgeo : sigma 1 (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (k + 1)
  have hp2 := hp.two_le
  have hbal_mul : sigma 1 b * p ^ (k + 1) + (p - 1) =
      2 * b * p ^ k * (p - 1) + sigma 1 b := by
    have h1 : sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + (p - 1) = 2 * (b * p ^ k) * (p - 1) := by
      calc sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + (p - 1)
          = (sigma 1 b * sigma 1 (p ^ k) + 1) * (p - 1) := by ring
        _ = (sigma 1 (b * p ^ k) + 1) * (p - 1) := by rw [← hsig_mul]
        _ = 2 * (b * p ^ k) * (p - 1) := by rw [hbal]
    have h2 : sigma 1 b * p ^ (k + 1) = sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + sigma 1 b := by
      rw [← hgeo]; ring
    linarith
  have hpk_gt_p : p < p ^ k := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hsb_gt_pm1 : p - 1 < sigma 1 b := by
    by_contra! hle
    have h1 : p ^ k * (2 * b * (p - 1)) + sigma 1 b = p ^ k * (sigma 1 b * p) + (p - 1) := by
      rw [pow_succ] at hbal_mul; linarith
    have hlt_coeff : sigma 1 b * p ≤ 2 * b * (p - 1) := by
      by_contra! hgt
      have : p ^ k * (2 * b * (p - 1)) < p ^ k * (sigma 1 b * p) :=
        Nat.mul_lt_mul_of_pos_left hgt (pow_pos hp.pos k)
      have : p ^ k * (sigma 1 b * p) + (p - 1) ≥ p ^ k * (2 * b * (p - 1)) + p ^ k + (p - 1) := by
        have hstep : 2 * b * (p - 1) + 1 ≤ sigma 1 b * p := hgt
        have := Nat.mul_le_mul_left (p ^ k) hstep
        linarith
      omega
    have hneq_coeff : sigma 1 b * p ≠ 2 * b * (p - 1) := by
      intro heq
      have hsb_eq : sigma 1 b = p - 1 := by
        have : p ^ k * (2 * b * (p - 1)) = p ^ k * (sigma 1 b * p) := by rw [heq]
        omega
      rw [hsb_eq] at heq
      have hpm1 : 0 < p - 1 := by omega
      have : p = 2 * b := Nat.eq_of_mul_eq_mul_right hpm1 (by linarith)
      have := Nat.odd_iff.mp hpo
      omega
    have hlt_strict : sigma 1 b * p + 1 ≤ 2 * b * (p - 1) := by omega
    have hge_pk : p ^ k * (sigma 1 b * p) + p ^ k ≤ p ^ k * (2 * b * (p - 1)) := by
      have := Nat.mul_le_mul_left (p ^ k) hlt_strict
      linarith
    omega
  have hp_le_sb : p ≤ sigma 1 b := by omega
  have h2b_lt : 2 * b * (p - 1) < sigma 1 b * p := by
    have h1 : p ^ k * (sigma 1 b * p) + (p - 1) = p ^ k * (2 * b * (p - 1)) + sigma 1 b := by
      rw [pow_succ] at hbal_mul; linarith
    by_contra! hle
    have : p ^ k * (sigma 1 b * p) ≤ p ^ k * (2 * b * (p - 1)) := Nat.mul_le_mul_left _ hle
    omega
  have hub : (2 * b - sigma 1 b) * p < 2 * b := by
    have hsub : (2 * b - sigma 1 b) * p + sigma 1 b * p = 2 * b * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hb_def.le]
    have hpm1_eq : 2 * b * (p - 1) + 2 * b = 2 * b * p := by
      calc 2 * b * (p - 1) + 2 * b = 2 * b * ((p - 1) + 1) := by ring
        _ = 2 * b * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdvd : p ^ k ∣ sigma 1 b + 1 - p := by
    have h1 : p ^ k * (sigma 1 b * p) + (p - 1) = p ^ k * (2 * b * (p - 1)) + sigma 1 b := by
      rw [pow_succ] at hbal_mul; linarith
    have h1' : p ^ k * (sigma 1 b * p) = p ^ k * (2 * b * (p - 1)) + (sigma 1 b + 1 - p) := by omega
    exact (Nat.dvd_add_right (dvd_mul_right (p ^ k) (2 * b * (p - 1)))).mp
      (h1' ▸ dvd_mul_right (p ^ k) (sigma 1 b * p))
  exact ⟨hp_le_sb, hub, hdvd⟩

/- ### Part 5: Proof of `4 ≤ t.primeFactors.card` -/

/-- Every odd almost-perfect square `t^2 > 1` has at least `4` distinct prime factors. -/
theorem almost_perfect_omega_ge_four {t : ℕ} (ht : 1 < t) (ho : Odd t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) : 4 ≤ t.primeFactors.card := by
  have ht0 : t ≠ 0 := by omega
  by_cases h3 : 3 ∣ t
  · obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props ho
    have heuler := euler_prod_strict_bound ht ho hbal
    set l := t.primeFactors.sort (· ≤ ·)
    rw [← hprod1, ← hprod2] at heuler
    have hge3 : ∀ p ∈ l, 3 ≤ p := by
      intro p hp
      obtain ⟨hp_prime, hp_odd, _⟩ := hprops p hp
      have := hp_prime.two_le; have := Nat.odd_iff.mp hp_odd; omega
    have h3in : 3 ∈ l := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, ht0⟩)
    by_contra! hsmall
    have hlen3 : l.length ≤ 3 := by omega
    match hl : l with
    | [] => simp at heuler
    | [p0] =>
      have h0 := hge3 p0 (by simp)
      simp at heuler; omega
    | [p0, p1] =>
      have h0 := hge3 p0 (by simp)
      simp at hlt
      obtain ⟨hp1, ho1, _⟩ := hprops p1 (by simp)
      have h1 : 5 ≤ p1 := (prime_ge_next hp1 ho1 (by omega : 3 < p1)).2.2.2.2.2 rfl
      have hle := list_prod_ratio_le (l := [p0, p1]) (m := [3, 5]) rfl
        (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
        (by decide) (by simp [h0, h1])
      exact ratio_contra heuler hle (by decide) (by decide)
    | [p0, p1, p2] =>
      have h0ge3 := hge3 p0 (by simp)
      simp at hlt h3in
      have hp0_3 : p0 = 3 := by rcases h3in with h | h | h <;> omega
      subst hp0_3
      obtain ⟨hp1, ho1, hd1⟩ := hprops p1 (by simp)
      obtain ⟨hp2, ho2, hd2⟩ := hprops p2 (by simp)
      have hp1_5 : p1 = 5 := by
        have h1ge5 : 5 ≤ p1 := (prime_ge_next hp1 ho1 hlt.1.1).2.2.2.2.2 rfl
        by_contra hne5
        have h1ge7 : 7 ≤ p1 := (prime_ge_next hp1 ho1 (by omega : 5 < p1)).1 rfl
        have h2ge11 : 11 ≤ p2 := (prime_ge_next hp2 ho2 (by omega : 7 < p2)).2.1 rfl
        have hle := list_prod_ratio_le (l := [3, p1, p2]) (m := [3, 7, 11]) rfl
          (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
          (by decide) (by simp [h1ge7, h2ge11])
        exact ratio_contra heuler hle (by decide) (by decide)
      subst hp1_5
      have hp2_le16 : p2 ≤ 16 := by
        by_contra! hge17
        have hle := list_prod_ratio_le (l := [3, 5, p2]) (m := [3, 5, 17]) rfl
          (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
          (by decide) (by simp [show 17 ≤ p2 by omega])
        exact ratio_contra heuler hle (by decide) (by decide)
      have hpf : t.primeFactors = {3, 5, p2} := by
        have hto : l.toFinset = t.primeFactors := by ext q; simp [l]
        rw [← hto, hl]; simp
      have hp2_cases : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
        have hpo := Nat.odd_iff.mp ho2
        have hne9 : p2 ≠ 9 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 9) hp2
        have hne15 : p2 ≠ 15 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 15) hp2
        omega
      rcases hp2_cases with rfl | rfl | rfl
      · exact almost_perfect_not_dvd_105 ht hbal
          ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2)
      · obtain ⟨q, hq, hq1, _⟩ := (mod_three_structure ht h3 hbal).2
        rw [hpf] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> omega
      · exact almost_perfect_not_dvd_195 ht hbal
          ((by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2)
    | _ :: _ :: _ :: _ :: _ => simp at hlen3; omega
  · have := almost_perfect_not_three_omega_ge_seven ht ho h3 hbal; omega

/- ### Part 6: Kernel-sound 4-prime box checker and proof of `5 ≤ t.primeFactors.card` -/

private def coordBadAP (p a p0 p1 p2 p3 : ℕ) : Bool :=
  (p % 3 == 1 && a % 3 == 2) ||
  (let s := geomSum p a; s % p0 == 0 || s % p1 == 0 || s % p2 == 0 || s % p3 == 0)

private def fixedBadAP (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  (!f0 && coordBadAP p0 a0 p0 p1 p2 p3) ||
  (!f1 && coordBadAP p1 a1 p0 p1 p2 p3) ||
  (!f2 && coordBadAP p2 a2 p0 p1 p2 p3) ||
  (!f3 && coordBadAP p3 a3 p0 p1 p2 p3)

private def singleFreeBadAP (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  match f0, f1, f2, f3 with
  | false, false, false, true =>
      (geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 + 1) % p3 != 0
  | false, false, true, false =>
      (geomSum p0 a0 * geomSum p1 a1 * geomSum p3 a3 + 1) % p2 != 0
  | false, true, false, false =>
      (geomSum p0 a0 * geomSum p2 a2 * geomSum p3 a3 + 1) % p1 != 0
  | true, false, false, false =>
      (geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 + 1) % p0 != 0
  | _, _, _, _ => false

private def eulerBadAP (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  let num :=
    (if f0 then p0 else geomSum p0 a0) *
    (if f1 then p1 else geomSum p1 a1) *
    (if f2 then p2 else geomSum p2 a2) *
    (if f3 then p3 else geomSum p3 a3)
  let den :=
    (if f0 then p0 - 1 else p0 ^ a0) *
    (if f1 then p1 - 1 else p1 ^ a1) *
    (if f2 then p2 - 1 else p2 ^ a2) *
    (if f3 then p3 - 1 else p3 ^ a3)
  let m := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  decide (num < 2 * den ∧ den < m * (2 * den - num))

private def floorBadAP (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) : Bool :=
  let m := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  let s := geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3
  decide (2 * m ≤ s)

private def stepAP (p a : ℕ) : ℕ :=
  if p % 3 == 1 && (a + 2) % 3 == 2 then 4 else 2

private def pickSplitAP (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : ℕ :=
  let v0 := p0 ^ (a0 + 1)
  let v1 := p1 ^ (a1 + 1)
  let v2 := p2 ^ (a2 + 1)
  let v3 := p3 ^ (a3 + 1)
  let best := if f0 then (0, v0) else (4, 0)
  let best := if f1 && (best.1 == 4 || v1 < best.2) then (1, v1) else best
  let best := if f2 && (best.1 == 4 || v2 < best.2) then (2, v2) else best
  let best := if f3 && (best.1 == 4 || v3 < best.2) then (3, v3) else best
  best.1

private def checkBoxAP :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, p0, p1, p2, p3, a0, a1, a2, a3, f0, f1, f2, f3 =>
    if fixedBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else if singleFreeBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else if floorBadAP p0 p1 p2 p3 a0 a1 a2 a3 then true
    else if eulerBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else
      match pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 with
      | 0 =>
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 a3 false f1 f2 f3 &&
        checkBoxAP fuel p0 p1 p2 p3 (a0 + stepAP p0 a0) a1 a2 a3 true f1 f2 f3
      | 1 =>
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 false f2 f3 &&
        checkBoxAP fuel p0 p1 p2 p3 a0 (a1 + stepAP p1 a1) a2 a3 f0 true f2 f3
      | 2 =>
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 false f3 &&
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 (a2 + stepAP p2 a2) a3 f0 f1 true f3
      | 3 =>
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 false &&
        checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 (a3 + stepAP p3 a3) f0 f1 f2 true
      | _ =>
        let m := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
        let s := geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3
        decide (s + 1 ≠ 2 * m)

private theorem coordBadAP_sound {t p p0 p1 p2 p3 : ℕ}
    (ht : 1 < t) (h3 : 3 ∣ t) (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2)
    (hp : p ∈ t.primeFactors)
    (h0 : p0 ∈ t.primeFactors) (h1 : p1 ∈ t.primeFactors)
    (h2 : p2 ∈ t.primeFactors) (h3m : p3 ∈ t.primeFactors)
    (hc : coordBadAP p (2 * t.factorization p) p0 p1 p2 p3 = true) : False := by
  have ht0 : t ≠ 0 := by omega
  have hpp := Nat.prime_of_mem_primeFactors hp
  simp only [coordBadAP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨hm3, ha3⟩ | hdiv
  · have hne1 := (mod_three_structure ht h3 hbal).1 p hp hm3
    omega
  · rw [geomSum_eq_sigma hpp] at hdiv
    rcases hdiv with ((h | h) | h) | h
    · exact prime_not_dvd_sigma_sq_factor ht0 hbal h0 hp (Nat.dvd_of_mod_eq_zero h)
    · exact prime_not_dvd_sigma_sq_factor ht0 hbal h1 hp (Nat.dvd_of_mod_eq_zero h)
    · exact prime_not_dvd_sigma_sq_factor ht0 hbal h2 hp (Nat.dvd_of_mod_eq_zero h)
    · exact prime_not_dvd_sigma_sq_factor ht0 hbal h3m hp (Nat.dvd_of_mod_eq_zero h)

private theorem single_prime_div_contradiction_ap {t b p k : ℕ}
    (hp : p.Prime) (hcop : b.Coprime p) (hk : 2 ≤ k)
    (heq : t ^ 2 = b * p ^ k) (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2)
    (hnd : (sigma 1 b + 1) % p ≠ 0) : False := by
  rw [heq] at hbal
  have hsig_mul : sigma 1 (b * p ^ k) = sigma 1 b * sigma 1 (p ^ k) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right k)
  have hgeo : sigma 1 (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (k + 1)
  have hbal_mul : sigma 1 b * p ^ (k + 1) + (p - 1) =
      2 * b * p ^ k * (p - 1) + sigma 1 b := by
    have h1 : sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + (p - 1) = 2 * (b * p ^ k) * (p - 1) := by
      calc sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + (p - 1)
          = (sigma 1 b * sigma 1 (p ^ k) + 1) * (p - 1) := by ring
        _ = (sigma 1 (b * p ^ k) + 1) * (p - 1) := by rw [← hsig_mul]
        _ = 2 * (b * p ^ k) * (p - 1) := by rw [hbal]
    have h2 : sigma 1 b * p ^ (k + 1) = sigma 1 b * (sigma 1 (p ^ k) * (p - 1)) + sigma 1 b := by
      rw [← hgeo]; ring
    linarith
  have hp2 := hp.two_le
  have hmod : (sigma 1 b * p ^ (k + 1) + p) = (2 * b * p ^ k * (p - 1)) + (sigma 1 b + 1) := by omega
  have hdvd_lhs : p ∣ sigma 1 b * p ^ (k + 1) + p := by
    refine dvd_add ?_ dvd_rfl
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hdvd_r1 : p ∣ 2 * b * p ^ k * (p - 1) := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _
  have hdvd : p ∣ sigma 1 b + 1 := (Nat.dvd_add_right hdvd_r1).mp (hmod ▸ hdvd_lhs)
  exact hnd (Nat.mod_eq_zero_of_dvd hdvd)

private theorem box_factor_le_ap {p e a : ℕ} (hp : p.Prime) (f : Bool)
    (hb : if f then a ≤ e else e = a) :
    sigma 1 (p ^ e) * (if f then p - 1 else p ^ a) ≤
      p ^ e * (if f then p else geomSum p a) := by
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [hb, geomSum_eq_sigma hp, mul_comm]
  | true =>
    simp only [↓reduceIte]
    exact (sigma_prime_pow_mul_pred_lt hp e).le

private theorem checkBoxAP_sound {t p0 p1 p2 p3 : ℕ}
    (ht : 1 < t) (h3 : 3 ∣ t) (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hpf : t.primeFactors = {p0, p1, p2, p3}) :
    ∀ fuel a0 a1 a2 a3 f0 f1 f2 f3,
      2 ≤ a0 → 2 ≤ a1 → 2 ≤ a2 → 2 ≤ a3 →
      Even a0 → Even a1 → Even a2 → Even a3 →
      (if f0 then a0 ≤ 2 * t.factorization p0 else 2 * t.factorization p0 = a0) →
      (if f1 then a1 ≤ 2 * t.factorization p1 else 2 * t.factorization p1 = a1) →
      (if f2 then a2 ≤ 2 * t.factorization p2 else 2 * t.factorization p2 = a2) →
      (if f3 then a3 ≤ 2 * t.factorization p3 else 2 * t.factorization p3 = a3) →
      checkBoxAP fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true → False := by
  have ht0 : t ≠ 0 := by omega
  have h0m : p0 ∈ t.primeFactors := by rw [hpf]; simp
  have h1m : p1 ∈ t.primeFactors := by rw [hpf]; simp
  have h2m : p2 ∈ t.primeFactors := by rw [hpf]; simp
  have h3m : p3 ∈ t.primeFactors := by rw [hpf]; simp
  have hne01 : p0 ≠ p1 := h01.ne
  have hne02 : p0 ≠ p2 := (h01.trans h12).ne
  have hne03 : p0 ≠ p3 := ((h01.trans h12).trans h23).ne
  have hne12 : p1 ≠ p2 := h12.ne
  have hne13 : p1 ≠ p3 := (h12.trans h23).ne
  have hne23 : p2 ≠ p3 := h23.ne
  set e0 := 2 * t.factorization p0
  set e1 := 2 * t.factorization p1
  set e2 := 2 * t.factorization p2
  set e3 := 2 * t.factorization p3
  have ht2_prod : t ^ 2 = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
    have hfac := Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 ht0)
    simp only [Finsupp.prod, Nat.support_factorization] at hfac
    rw [Nat.primeFactors_pow t (by decide), hpf,
        Finset.prod_insert (by simp [hne01, hne02, hne03]),
        Finset.prod_insert (by simp [hne12, hne13]),
        Finset.prod_insert (by simp [hne23]), Finset.prod_singleton] at hfac
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    calc t ^ 2 = p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * p3 ^ e3)) := hfac.symm
      _ = p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by ring
  have hsig_prod : sigma 1 (t ^ 2) =
      sigma 1 (p0 ^ e0) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) := by
    rw [sigma_sq_prime_factor_product ht0, hpf,
        Finset.prod_insert (by simp [hne01, hne02, hne03]),
        Finset.prod_insert (by simp [hne12, hne13]),
        Finset.prod_insert (by simp [hne23]), Finset.prod_singleton]
    ring
  intro fuel
  induction fuel with
  | zero => intros; simp [checkBoxAP] at *
  | succ fuel ih =>
    intro a0 a1 a2 a3 f0 f1 f2 f3 ha0 ha1 ha2 ha3 hev0 hev1 hev2 hev3 hb0 hb1 hb2 hb3 hchk
    simp only [checkBoxAP] at hchk
    by_cases hfb : fixedBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · simp only [fixedBadAP, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfb
      rcases hfb with (((⟨hf, hc⟩ | ⟨hf, hc⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩)
      · rw [hf] at hb0; simp at hb0; exact coordBadAP_sound ht h3 hbal h0m h0m h1m h2m h3m (by rwa [← hb0] at hc)
      · rw [hf] at hb1; simp at hb1; exact coordBadAP_sound ht h3 hbal h1m h0m h1m h2m h3m (by rwa [← hb1] at hc)
      · rw [hf] at hb2; simp at hb2; exact coordBadAP_sound ht h3 hbal h2m h0m h1m h2m h3m (by rwa [← hb2] at hc)
      · rw [hf] at hb3; simp at hb3; exact coordBadAP_sound ht h3 hbal h3m h0m h1m h2m h3m (by rwa [← hb3] at hc)
    rw [if_neg hfb] at hchk
    by_cases hsf : singleFreeBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · unfold singleFreeBadAP at hsf
      cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;> simp at hsf hb0 hb1 hb2 hb3
      · have hsb := sigma_triple hp0 hp1 hp2 hne01 hne02 hne12 (a0 := a0) (a1 := a1) (a2 := a2)
        exact single_prime_div_contradiction_ap (k := e3) hp3
          (coprime_triple_fourth hp0 hp1 hp2 hp3 hne03 hne13 hne23 (a0 := a0) (a1 := a1) (a2 := a2))
          (by omega) (by rw [ht2_prod, hb0, hb1, hb2]) hbal (by rw [hsb]; exact hsf)
      · have hsb := sigma_triple hp0 hp1 hp3 hne01 hne03 hne13 (a0 := a0) (a1 := a1) (a2 := a3)
        exact single_prime_div_contradiction_ap (k := e2) hp2
          (coprime_triple_fourth hp0 hp1 hp3 hp2 hne02 hne12 hne23.symm (a0 := a0) (a1 := a1) (a2 := a3))
          (by omega) (by rw [ht2_prod, hb0, hb1, hb3]; ring) hbal (by rw [hsb]; exact hsf)
      · have hsb := sigma_triple hp0 hp2 hp3 hne02 hne03 hne23 (a0 := a0) (a1 := a2) (a2 := a3)
        exact single_prime_div_contradiction_ap (k := e1) hp1
          (coprime_triple_fourth hp0 hp2 hp3 hp1 hne01 hne12.symm hne13.symm (a0 := a0) (a1 := a2) (a2 := a3))
          (by omega) (by rw [ht2_prod, hb0, hb2, hb3]; ring) hbal (by rw [hsb]; exact hsf)
      · have hsb := sigma_triple hp1 hp2 hp3 hne12 hne13 hne23 (a0 := a1) (a1 := a2) (a2 := a3)
        exact single_prime_div_contradiction_ap (k := e0) hp0
          (coprime_triple_fourth hp1 hp2 hp3 hp0 hne01.symm hne02.symm hne03.symm (a0 := a1) (a1 := a2) (a2 := a3))
          (by omega) (by rw [ht2_prod, hb1, hb2, hb3]; ring) hbal (by rw [hsb]; exact hsf)
    rw [if_neg hsf] at hchk
    have hle0 : a0 ≤ e0 := by cases f0 <;> simp at hb0 <;> omega
    have hle1 : a1 ≤ e1 := by cases f1 <;> simp at hb1 <;> omega
    have hle2 : a2 ≤ e2 := by cases f2 <;> simp at hb2 <;> omega
    have hle3 : a3 ≤ e3 := by cases f3 <;> simp at hb3 <;> omega
    let m := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hm_dvd : m ∣ t ^ 2 := by
      rw [ht2_prod]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow p0 hle0) (pow_dvd_pow p1 hle1))
          (pow_dvd_pow p2 hle2)) (pow_dvd_pow p3 hle3)
    by_cases hflb : floorBadAP p0 p1 p2 p3 a0 a1 a2 a3 = true
    · simp only [floorBadAP, decide_eq_true_eq] at hflb
      have hsm : sigma 1 m = geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 :=
        sigma_quad hp0 hp1 hp2 hp3 hne01 hne02 hne03 hne12 hne13 hne23
      exact not_dvd_sq_of_abundant ht hbal (hsm.symm ▸ hflb) hm_dvd
    rw [if_neg hflb] at hchk
    by_cases heb : eulerBadAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · simp only [eulerBadAP, decide_eq_true_eq] at heb
      have hbf0 := box_factor_le_ap hp0 f0 hb0
      have hbf1 := box_factor_le_ap hp1 f1 hb1
      have hbf2 := box_factor_le_ap hp2 f2 hb2
      have hbf3 := box_factor_le_ap hp3 f3 hb3
      let d0 := if f0 then p0 - 1 else p0 ^ a0
      let d1 := if f1 then p1 - 1 else p1 ^ a1
      let d2 := if f2 then p2 - 1 else p2 ^ a2
      let d3 := if f3 then p3 - 1 else p3 ^ a3
      let n0 := if f0 then p0 else geomSum p0 a0
      let n1 := if f1 then p1 else geomSum p1 a1
      let n2 := if f2 then p2 else geomSum p2 a2
      let n3 := if f3 then p3 else geomSum p3 a3
      have hmul : sigma 1 (t ^ 2) * (d0 * d1 * d2 * d3) ≤ t ^ 2 * (n0 * n1 * n2 * n3) := by
        have h01' := Nat.mul_le_mul hbf0 hbf1
        have h23' := Nat.mul_le_mul hbf2 hbf3
        have hall := Nat.mul_le_mul h01' h23'
        calc sigma 1 (t ^ 2) * (d0 * d1 * d2 * d3)
            = (sigma 1 (p0 ^ e0) * d0 * (sigma 1 (p1 ^ e1) * d1)) *
              (sigma 1 (p2 ^ e2) * d2 * (sigma 1 (p3 ^ e3) * d3)) := by rw [hsig_prod]; ring
          _ ≤ (p0 ^ e0 * n0 * (p1 ^ e1 * n1)) * (p2 ^ e2 * n2 * (p3 ^ e3 * n3)) := hall
          _ = (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (n0 * n1 * n2 * n3) := by ring
          _ = t ^ 2 * (n0 * n1 * n2 * n3) := by rw [← ht2_prod]
      have hm_le_t2 : m ≤ t ^ 2 := Nat.le_of_dvd (by nlinarith) hm_dvd
      have hD_lt : d0 * d1 * d2 * d3 < t ^ 2 * (2 * (d0 * d1 * d2 * d3) - n0 * n1 * n2 * n3) :=
        lt_of_lt_of_le heb.2 (Nat.mul_le_mul_right _ hm_le_t2)
      have hsub_add : t ^ 2 * (2 * (d0 * d1 * d2 * d3) - n0 * n1 * n2 * n3) +
          t ^ 2 * (n0 * n1 * n2 * n3) = 2 * t ^ 2 * (d0 * d1 * d2 * d3) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel heb.1.le]; ring
      have h2t2 : 2 * t ^ 2 * (d0 * d1 * d2 * d3) =
          sigma 1 (t ^ 2) * (d0 * d1 * d2 * d3) + (d0 * d1 * d2 * d3) := by
        calc 2 * t ^ 2 * (d0 * d1 * d2 * d3)
            = (sigma 1 (t ^ 2) + 1) * (d0 * d1 * d2 * d3) := by rw [hbal]
          _ = sigma 1 (t ^ 2) * (d0 * d1 * d2 * d3) + (d0 * d1 * d2 * d3) := by ring
      omega
    rw [if_neg heb] at hchk
    -- Recursive split or all-fixed exact check
    have hm3 := (mod_three_structure ht h3 hbal).1
    have hsplit_step : ∀ {p a : ℕ}, p ∈ t.primeFactors → Even a → a < 2 * t.factorization p →
        a + stepAP p a ≤ 2 * t.factorization p ∧ Even (a + stepAP p a) := by
      intro p a hpm heva hlt_a
      unfold stepAP
      obtain ⟨k, hk⟩ := heva
      by_cases hcond : p % 3 == 1 && (a + 2) % 3 == 2
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hne1 := hm3 p hpm hcond.1
        refine ⟨by omega, ⟨k + 2, by omega⟩⟩
      · rw [if_neg hcond]
        refine ⟨by omega, ⟨k + 1, by omega⟩⟩
    have hpick : pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 0 ∨
        pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 1 ∨
        pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 2 ∨
        pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 3 ∨
        (f0 = false ∧ f1 = false ∧ f2 = false ∧ f3 = false ∧
          4 ≤ pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3) := by
      unfold pickSplitAP
      dsimp only
      let b0 : ℕ × ℕ := if f0 then (0, p0 ^ (a0 + 1)) else (4, 0)
      let b1 : ℕ × ℕ := if f1 && (b0.1 == 4 || p1 ^ (a1 + 1) < b0.2) then (1, p1 ^ (a1 + 1)) else b0
      let b2 : ℕ × ℕ := if f2 && (b1.1 == 4 || p2 ^ (a2 + 1) < b1.2) then (2, p2 ^ (a2 + 1)) else b1
      let b3 : ℕ × ℕ := if f3 && (b2.1 == 4 || p3 ^ (a3 + 1) < b2.2) then (3, p3 ^ (a3 + 1)) else b2
      change b3.1 = 0 ∨ b3.1 = 1 ∨ b3.1 = 2 ∨ b3.1 = 3 ∨
        (f0 = false ∧ f1 = false ∧ f2 = false ∧ f3 = false ∧ 4 ≤ b3.1)
      have h0 : b0.1 = 0 ∨ (f0 = false ∧ b0.1 = 4) := by cases f0 <;> simp [b0]
      have h1 : b1.1 = 0 ∨ b1.1 = 1 ∨ (f0 = false ∧ f1 = false ∧ b1.1 = 4) := by
        by_cases hc : (f1 && (b0.1 == 4 || p1 ^ (a1 + 1) < b0.2)) = true
        · have : b1 = (1, p1 ^ (a1 + 1)) := if_pos hc
          rw [this]; exact Or.inr (Or.inl rfl)
        · have hb1 : b1 = b0 := if_neg hc
          rw [hb1]
          rcases h0 with h0' | ⟨hf0, h4⟩
          · exact Or.inl h0'
          · cases f1
            · exact Or.inr (Or.inr ⟨hf0, rfl, h4⟩)
            · simp [h4] at hc
      have h2 : b2.1 = 0 ∨ b2.1 = 1 ∨ b2.1 = 2 ∨ (f0 = false ∧ f1 = false ∧ f2 = false ∧ b2.1 = 4) := by
        by_cases hc : (f2 && (b1.1 == 4 || p2 ^ (a2 + 1) < b1.2)) = true
        · have : b2 = (2, p2 ^ (a2 + 1)) := if_pos hc
          rw [this]; exact Or.inr (Or.inr (Or.inl rfl))
        · have hb2 : b2 = b1 := if_neg hc
          rw [hb2]
          rcases h1 with h0' | h1' | ⟨hf0, hf1, h4⟩
          · exact Or.inl h0'
          · exact Or.inr (Or.inl h1')
          · cases f2
            · exact Or.inr (Or.inr (Or.inr ⟨hf0, hf1, rfl, h4⟩))
            · simp [h4] at hc
      by_cases hc : (f3 && (b2.1 == 4 || p3 ^ (a3 + 1) < b2.2)) = true
      · have : b3 = (3, p3 ^ (a3 + 1)) := if_pos hc
        rw [this]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hb3 : b3 = b2 := if_neg hc
        rw [hb3]
        rcases h2 with h0' | h1' | h2' | ⟨hf0, hf1, hf2, h4⟩
        · exact Or.inl h0'
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr (Or.inl h2'))
        · cases f3
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf0, hf1, hf2, rfl, by omega⟩)))
          · simp [h4] at hc
    rcases hpick with hs | hs | hs | hs | ⟨rfl, rfl, rfl, rfl, hge4⟩
    · rw [hs] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : e0 = a0
      · exact ih a0 a1 a2 a3 false f1 f2 f3 ha0 ha1 ha2 ha3 hev0 hev1 hev2 hev3
          (by simpa using heq) hb1 hb2 hb3 hchk.1
      · have hst := hsplit_step h0m hev0 (by omega)
        exact ih (a0 + stepAP p0 a0) a1 a2 a3 true f1 f2 f3 (by unfold stepAP; split_ifs <;> omega)
          ha1 ha2 ha3 hst.2 hev1 hev2 hev3 (by simpa using hst.1) hb1 hb2 hb3 hchk.2
    · rw [hs] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : e1 = a1
      · exact ih a0 a1 a2 a3 f0 false f2 f3 ha0 ha1 ha2 ha3 hev0 hev1 hev2 hev3
          hb0 (by simpa using heq) hb2 hb3 hchk.1
      · have hst := hsplit_step h1m hev1 (by omega)
        exact ih a0 (a1 + stepAP p1 a1) a2 a3 f0 true f2 f3 ha0 (by unfold stepAP; split_ifs <;> omega)
          ha2 ha3 hev0 hst.2 hev2 hev3 hb0 (by simpa using hst.1) hb2 hb3 hchk.2
    · rw [hs] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : e2 = a2
      · exact ih a0 a1 a2 a3 f0 f1 false f3 ha0 ha1 ha2 ha3 hev0 hev1 hev2 hev3
          hb0 hb1 (by simpa using heq) hb3 hchk.1
      · have hst := hsplit_step h2m hev2 (by omega)
        exact ih a0 a1 (a2 + stepAP p2 a2) a3 f0 f1 true f3 ha0 ha1 (by unfold stepAP; split_ifs <;> omega)
          ha3 hev0 hev1 hst.2 hev3 hb0 hb1 (by simpa using hst.1) hb3 hchk.2
    · rw [hs] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : e3 = a3
      · exact ih a0 a1 a2 a3 f0 f1 f2 false ha0 ha1 ha2 ha3 hev0 hev1 hev2 hev3
          hb0 hb1 hb2 (by simpa using heq) hchk.1
      · have hst := hsplit_step h3m hev3 (by omega)
        exact ih a0 a1 a2 (a3 + stepAP p3 a3) f0 f1 f2 true ha0 ha1 ha2 (by unfold stepAP; split_ifs <;> omega)
          hev0 hev1 hev2 hst.2 hb0 hb1 hb2 (by simpa using hst.1) hchk.2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb1 hb2 hb3
      have h4 : pickSplitAP p0 p1 p2 p3 a0 a1 a2 a3 false false false false = 4 := rfl
      rw [h4] at hchk
      have hne_eq : geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 + 1 ≠ 2 * m := by
        simpa using hchk
      have hteq : t ^ 2 = m := by rw [ht2_prod, hb0, hb1, hb2, hb3]
      have hsm : sigma 1 m = geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 :=
        sigma_quad hp0 hp1 hp2 hp3 hne01 hne02 hne03 hne12 hne13 hne23
      rw [hteq, hsm] at hbal
      exact hne_eq hbal

/- ### Part 7: Certifying all 105 surviving 4-prime supports in the Lean kernel -/

private def initFloorAP (p : ℕ) : ℕ := if p % 3 == 1 then 4 else 2

private def checkSupportAP (p1 p2 p3 : ℕ) (fix3 : Bool) : Bool :=
  checkBoxAP 10 3 p1 p2 p3 2 (initFloorAP p1) (initFloorAP p2) (initFloorAP p3) (!fix3) true true true

private def isPrimeB (m : ℕ) : Bool :=
  decide (Nat.Prime m)

private def checkRangeAP (p1 p2 lo hi : ℕ) (need1Mod3 fix3 : Bool) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let p3 := lo + k
    if isPrimeB p3 && (!need1Mod3 || p3 % 3 == 1) then checkSupportAP p1 p2 p3 fix3 else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_7_11 : checkRangeAP 7 11 13 27 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_7_13 : checkRangeAP 7 13 17 20 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_5_11 : checkRangeAP 5 11 13 144 true true = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_5_17 : checkRangeAP 5 17 19 256 true false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_5_19 : checkRangeAP 5 19 23 96 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_5_23 : checkRangeAP 5 23 29 51 true false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ap_3_5_29 : checkRangeAP 5 29 31 35 true false = true := by decide +kernel

private theorem checkRangeAP_elim {t p1 p2 p3 lo hi : ℕ} {need1Mod3 fix3 : Bool}
    (ht : 1 < t) (h3 : 3 ∣ t) (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : 3 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hpf : t.primeFactors = {3, p1, p2, p3})
    (hlo : lo ≤ p3) (hhi : p3 < hi)
    (hmod3 : need1Mod3 = true → p3 % 3 = 1)
    (hfix3 : fix3 = true → t.factorization 3 = 1)
    (hcert : checkRangeAP p1 p2 lo hi need1Mod3 fix3 = true) : False := by
  have ht0 : t ≠ 0 := by omega
  have hall := List.all_eq_true.mp hcert (p3 - lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hlo] at hall
  have hp3b : isPrimeB p3 = true := by simp [isPrimeB, hp3]
  have hcond : (isPrimeB p3 && (!need1Mod3 || p3 % 3 == 1)) = true := by
    cases need1Mod3
    · simp [hp3b]
    · simp [hp3b, hmod3 rfl]
  rw [if_pos hcond] at hall
  have hfl : ∀ q ∈ t.primeFactors, initFloorAP q ≤ 2 * t.factorization q := by
    intro q hq
    have hqpos : 1 ≤ t.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd ht0 (Nat.dvd_of_mem_primeFactors hq)
    unfold initFloorAP
    by_cases hq1 : q % 3 == 1
    · rw [if_pos hq1]
      have hne1 := (mod_three_structure ht h3 hbal).1 q hq (by simpa using hq1)
      omega
    · rw [if_neg hq1]; omega
  have hfl_ge2 : ∀ q, 2 ≤ initFloorAP q := by intro q; unfold initFloorAP; split_ifs <;> omega
  have hfl_ev : ∀ q, Even (initFloorAP q) := by
    intro q; unfold initFloorAP; split_ifs
    · exact ⟨2, by ring⟩
    · exact ⟨1, by ring⟩
  have h1m : p1 ∈ t.primeFactors := by rw [hpf]; simp
  have h2m : p2 ∈ t.primeFactors := by rw [hpf]; simp
  have h3m : p3 ∈ t.primeFactors := by rw [hpf]; simp
  have h3pos : 1 ≤ t.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ht0 h3
  have hb0 : if !fix3 then 2 ≤ 2 * t.factorization 3 else 2 * t.factorization 3 = 2 := by
    cases fix3
    · simp; omega
    · simp [hfix3 rfl]
  exact checkBoxAP_sound ht h3 hbal Nat.prime_three hp1 hp2 hp3 h01 h12 h23 hpf
    10 2 (initFloorAP p1) (initFloorAP p2) (initFloorAP p3) (!fix3) true true true
    (by decide) (hfl_ge2 p1) (hfl_ge2 p2) (hfl_ge2 p3)
    ⟨1, by ring⟩ (hfl_ev p1) (hfl_ev p2) (hfl_ev p3)
    hb0 (by simpa using hfl p1 h1m) (by simpa using hfl p2 h2m) (by simpa using hfl p3 h3m) hall

/-- Main structural theorem: every odd almost-perfect square `t^2 > 1` has at least `5` distinct
prime factors (unconditional, arbitrary exponents, arbitrary magnitude). -/
theorem almost_perfect_omega_ge_five {t : ℕ} (ht : 1 < t) (ho : Odd t)
    (hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2) : 5 ≤ t.primeFactors.card := by
  have ht0 : t ≠ 0 := by omega
  have hge4 := almost_perfect_omega_ge_four ht ho hbal
  by_cases h3 : 3 ∣ t
  · by_contra! hlt5
    have hcard4 : t.primeFactors.card = 4 := by omega
    obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props ho
    have heuler := euler_prod_strict_bound ht ho hbal
    set l := t.primeFactors.sort (· ≤ ·)
    rw [← hprod1, ← hprod2] at heuler
    have hlen4 : l.length = 4 := by omega
    have h3in : 3 ∈ l := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, ht0⟩)
    match hl : l with
    | [p0, p1, p2, p3] =>
      simp at hlt h3in
      obtain ⟨h01, h02, h03⟩ := hlt.1
      obtain ⟨h12, h13⟩ := hlt.2.1
      have h23 : p2 < p3 := hlt.2.2
      obtain ⟨hp0, ho0, _⟩ := hprops p0 (by simp)
      have h0ge3 : 3 ≤ p0 := by have := hp0.two_le; have := Nat.odd_iff.mp ho0; omega
      have hp0_3 : p0 = 3 := by rcases h3in with h | h | h | h <;> omega
      subst hp0_3
      obtain ⟨hp1, ho1, hd1⟩ := hprops p1 (by simp)
      obtain ⟨hp2, ho2, hd2⟩ := hprops p2 (by simp)
      obtain ⟨hp3, ho3, hd3⟩ := hprops p3 (by simp)
      have hpf : t.primeFactors = {3, p1, p2, p3} := by
        have hto : l.toFinset = t.primeFactors := by ext q; simp [l]
        rw [← hto, hl]; simp
      have hforce_p3 : p1 % 3 = 2 → p2 % 3 = 2 → p3 % 3 = 1 := by
        intro h1m3 h2m3
        obtain ⟨q, hq, hq1, _⟩ := (mod_three_structure ht h3 hbal).2
        rw [hpf] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega
      have hp1_cases : p1 = 5 ∨ p1 = 7 := by
        have h1ge5 : 5 ≤ p1 := (prime_ge_next hp1 ho1 h01).2.2.2.2.2 rfl
        by_contra hneither
        have h1ge11 : 11 ≤ p1 := by
          have h1o := Nat.odd_iff.mp ho1
          have hne9 : p1 ≠ 9 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 9) hp1
          omega
        have h2ge13 : 13 ≤ p2 := (prime_ge_next hp2 ho2 (by omega : 11 < p2)).2.2.1 rfl
        have h3ge17 : 17 ≤ p3 := (prime_ge_next hp3 ho3 (by omega : 13 < p3)).2.2.2.1 rfl
        have hle := list_prod_ratio_le (l := [3, p1, p2, p3]) (m := [3, 11, 13, 17]) rfl
          (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
          (by decide) (by simp [h1ge11, h2ge13, h3ge17])
        exact ratio_contra heuler hle (by decide) (by decide)
      rcases hp1_cases with rfl | rfl
      · have hp2_le29 : p2 ≤ 29 := by
          by_contra! hge30
          have h2ge31 : 31 ≤ p2 := by have := Nat.odd_iff.mp ho2; omega
          have h3ge37 : 37 ≤ p3 := by
            have h3o := Nat.odd_iff.mp ho3
            have hne33 : p3 ≠ 33 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 33) hp3
            have hne35 : p3 ≠ 35 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 35) hp3
            omega
          have hle := list_prod_ratio_le (l := [3, 5, p2, p3]) (m := [3, 5, 31, 37]) rfl
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
            (by decide) (by simp [h2ge31, h3ge37])
          exact ratio_contra heuler hle (by decide) (by decide)
        have hp2_cases : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 := by
          have h2o := Nat.odd_iff.mp ho2
          have hne9 : p2 ≠ 9 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 9) hp2
          have hne15 : p2 ≠ 15 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 15) hp2
          have hne21 : p2 ≠ 21 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 21) hp2
          have hne25 : p2 ≠ 25 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 25) hp2
          have hne27 : p2 ≠ 27 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 27) hp2
          omega
        rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact almost_perfect_not_dvd_105 ht hbal
            ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2)
        · -- (3, 5, 11, p3): 165 | t => v_3(t) = 1 => (13/9)*(5/4)*(11/10)*(p3/(p3-1)) > 2 => p3 < 144!
          have h165 : 165 ∣ t :=
            (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2
          have hv3 := almost_perfect_165_forces_v3_eq_one ht hbal h165
          have hp3_lt144 : p3 < 144 := by
            by_contra! hge144
            set e5 := 2 * t.factorization 5
            set e11 := 2 * t.factorization 11
            set ep3 := 2 * t.factorization p3
            have hsig : sigma 1 (t ^ 2) = 13 * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) * sigma 1 (p3 ^ ep3) := by
              rw [sigma_sq_prime_factor_product ht0, hpf,
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton, hv3, show sigma 1 (3 ^ (2 * 1)) = 13 by decide]
              ring
            have hfac : t ^ 2 = 9 * 5 ^ e5 * 11 ^ e11 * p3 ^ ep3 := by
              have h0 := Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 ht0)
              simp only [Finsupp.prod, Nat.support_factorization] at h0
              rw [Nat.primeFactors_pow t (by decide), hpf,
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton] at h0
              simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hv3] at h0
              calc t ^ 2 = 3 ^ (2 * 1) * (5 ^ e5 * (11 ^ e11 * p3 ^ ep3)) := h0.symm
                _ = 9 * 5 ^ e5 * 11 ^ e11 * p3 ^ ep3 := by ring
            have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) e5
            have h11lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 11) e11
            have hp3lt := sigma_prime_pow_mul_pred_lt hp3 ep3
            have hmul : sigma 1 (t ^ 2) * (9 * 4 * 10 * (p3 - 1)) < t ^ 2 * (13 * 5 * 11 * p3) := by
              have h01' := Nat.mul_lt_mul'' h5lt h11lt
              have h23' := Nat.mul_lt_mul'' h01' hp3lt
              have hall := Nat.mul_lt_mul_of_pos_left h23' (by decide : 0 < 13 * 9)
              calc sigma 1 (t ^ 2) * (9 * 4 * 10 * (p3 - 1))
                  = 13 * 9 * ((sigma 1 (5 ^ e5) * 4 * (sigma 1 (11 ^ e11) * 10)) *
                      (sigma 1 (p3 ^ ep3) * (p3 - 1))) := by rw [hsig]; ring
                _ < 13 * 9 * ((5 ^ e5 * 5 * (11 ^ e11 * 11)) * (p3 ^ ep3 * p3)) := hall
                _ = (9 * 5 ^ e5 * 11 ^ e11 * p3 ^ ep3) * (13 * 5 * 11 * p3) := by ring
                _ = t ^ 2 * (13 * 5 * 11 * p3) := by rw [← hfac]
            -- Since 9*4*10*(p3-1) = 360*(p3-1) < 9 * 25 * 121 * p3^2 <= t^2:
            have h5pos : 2 ≤ e5 := by
              have := (by decide : Nat.Prime 5).factorization_pos_of_dvd ht0 hd1; omega
            have h11pos : 2 ≤ e11 := by
              have := (by decide : Nat.Prime 11).factorization_pos_of_dvd ht0 hd2; omega
            have hp3pos : 2 ≤ ep3 := by
              have := hp3.factorization_pos_of_dvd ht0 hd3; omega
            have ht2_big : 360 * (p3 - 1) < t ^ 2 := by
              have h1 : 25 ≤ 5 ^ e5 := by
                calc 25 = 5 ^ 2 := by decide
                  _ ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) h5pos
              have h2 : 121 ≤ 11 ^ e11 := by
                calc 121 = 11 ^ 2 := by decide
                  _ ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) h11pos
              have h3' : p3 ≤ p3 ^ ep3 := by
                calc p3 = p3 ^ 1 := (pow_one p3).symm
                  _ ≤ p3 ^ ep3 := Nat.pow_le_pow_right hp3.pos (by omega)
              calc 360 * (p3 - 1) < 9 * 25 * 121 * p3 := by omega
                _ ≤ 9 * 5 ^ e5 * 11 ^ e11 * p3 ^ ep3 :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) h2) h3'
                _ = t ^ 2 := hfac.symm
            have hstep : 2 * t ^ 2 * (360 * (p3 - 1)) =
                sigma 1 (t ^ 2) * (360 * (p3 - 1)) + 360 * (p3 - 1) := by
              calc 2 * t ^ 2 * (360 * (p3 - 1))
                  = (sigma 1 (t ^ 2) + 1) * (360 * (p3 - 1)) := by rw [hbal]
                _ = sigma 1 (t ^ 2) * (360 * (p3 - 1)) + 360 * (p3 - 1) := by ring
            have hlin : 715 * p3 + 1 ≤ 720 * (p3 - 1) := by omega
            have hmul2 : t ^ 2 * (715 * p3 + 1) ≤ t ^ 2 * (720 * (p3 - 1)) :=
              Nat.mul_le_mul_left (t ^ 2) hlin
            have hring1 : t ^ 2 * (715 * p3 + 1) = t ^ 2 * (13 * 5 * 11 * p3) + t ^ 2 := by ring
            have hring2 : t ^ 2 * (720 * (p3 - 1)) = 2 * t ^ 2 * (360 * (p3 - 1)) := by ring
            have hring3 : 9 * 4 * 10 * (p3 - 1) = 360 * (p3 - 1) := by ring
            rw [hring3] at hmul
            omega
          have hp3_ge13 : 13 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.1 rfl
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge13 hp3_lt144 (fun _ => hforce_p3 (by decide) (by decide)) (fun _ => hv3) cert_ap_3_5_11
        · exact almost_perfect_not_dvd_195 ht hbal
            ((by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2)
        · have hp3_lt256 : p3 < 256 := by simp at heuler; omega
          have hp3_ge19 : 19 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.2.2.1 rfl
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge19 hp3_lt256 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_ap_3_5_17
        · have hp3_lt96 : p3 < 96 := by simp at heuler; omega
          have hp3_ge23 : 23 ≤ p3 := by
            have h3o := Nat.odd_iff.mp ho3
            have hne21 : p3 ≠ 21 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 21) hp3
            omega
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge23 hp3_lt96 (fun h => by simp at h) (fun h => by simp at h) cert_ap_3_5_19
        · have hp3_lt51 : p3 < 51 := by simp at heuler; omega
          have hp3_ge29 : 29 ≤ p3 := by
            have h3o := Nat.odd_iff.mp ho3
            have hne25 : p3 ≠ 25 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 25) hp3
            have hne27 : p3 ≠ 27 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 27) hp3
            omega
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge29 hp3_lt51 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_ap_3_5_23
        · have hp3_lt35 : p3 < 35 := by simp at heuler; omega
          have hp3_ge31 : 31 ≤ p3 := by have := Nat.odd_iff.mp ho3; omega
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge31 hp3_lt35 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_ap_3_5_29
      · have hp2_cases : p2 = 11 ∨ p2 = 13 := by
          have h2ge11 : 11 ≤ p2 := (prime_ge_next hp2 ho2 h12).2.1 rfl
          have h2o := Nat.odd_iff.mp ho2
          by_contra hneither
          have h2ge17 : 17 ≤ p2 := (prime_ge_next hp2 ho2 (by omega : 13 < p2)).2.2.2.1 rfl
          have h3ge19 : 19 ≤ p3 := (prime_ge_next hp3 ho3 (by omega : 17 < p3)).2.2.2.2.1 rfl
          have hle := list_prod_ratio_le (l := [3, 7, p2, p3]) (m := [3, 7, 17, 19]) rfl
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
            (by decide) (by simp [h2ge17, h3ge19])
          exact ratio_contra heuler hle (by decide) (by decide)
        rcases hp2_cases with rfl | rfl
        · have hp3_lt27 : p3 < 27 := by simp at heuler; omega
          have hp3_ge13 : 13 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.1 rfl
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge13 hp3_lt27 (fun h => by simp at h) (fun h => by simp at h) cert_ap_3_7_11
        · have hp3_lt20 : p3 < 20 := by simp at heuler; omega
          have hp3_ge17 : 17 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.2.1 rfl
          exact checkRangeAP_elim ht h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge17 hp3_lt20 (fun h => by simp at h) (fun h => by simp at h) cert_ap_3_7_13
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen4; try omega
  · have := almost_perfect_not_three_omega_ge_seven ht ho h3 hbal; omega

/- ### Part 8: Largest-prime-power cofactor reduction (`H1`, `H2`, `cofactor_criterion`, `main`) -/

/-- Geometric-series cofactor reconstruction for odd almost-perfect squares: any odd cofactor `c`
and coprime odd prime power `p^e` (`1 ≤ e`) satisfying the cleared-denominator balance equation
produce an odd almost-perfect square `(c * p^e)^2 > 1`. -/
def H1 : Prop :=
  ∀ c p e : ℕ, Odd c → p.Prime → Odd p → c.Coprime p → 1 ≤ e →
    sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1) = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) →
    1 < c * p ^ e ∧ Odd (c * p ^ e) ∧
    (∑ d ∈ ((c * p ^ e) ^ 2).divisors, d) + 1 = 2 * (c * p ^ e) ^ 2

/-- Largest-prime-power cofactor target for odd almost-perfect squares: find an odd cofactor `c`
with `4 ≤ c.primeFactors.card` (`6 ≤ c.primeFactors.card` if `¬ 3 ∣ c`), avoiding `105` and `195`,
satisfying `165 ∣ c → v_3(c) = 1`, `c.Coprime (σ(c^2))`, `σ(c^2) < 2*c^2`, and a strictly larger
odd prime power `p^e` obeying `(2*c^2 - σ(c^2)) * p < 2*c^2`, `p^(2*e) ∣ σ(c^2) + 1 - p`,
the mod-3 exponent law, and the cleared-denominator almost-perfect balance equation. -/
def H2 : Prop :=
  ∃ c p e : ℕ,
    Odd c ∧ p.Prime ∧ Odd p ∧ c.Coprime p ∧ 1 ≤ e ∧
    (∀ q ∈ c.primeFactors, q < p) ∧
    4 ≤ c.primeFactors.card ∧
    (¬ 3 ∣ c → 6 ≤ c.primeFactors.card) ∧
    ¬ 105 ∣ c ∧ ¬ 195 ∣ c ∧
    (165 ∣ c → c.factorization 3 = 1) ∧
    sigma 1 (c ^ 2) < 2 * c ^ 2 ∧
    (2 * c ^ 2 - sigma 1 (c ^ 2)) * p < 2 * c ^ 2 ∧
    c.Coprime (sigma 1 (c ^ 2)) ∧
    p ^ (2 * e) ∣ sigma 1 (c ^ 2) + 1 - p ∧
    (3 ∣ c →
      (p % 3 = 1 → e % 3 ≠ 1) ∧
      (∀ q ∈ c.primeFactors, q % 3 = 1 → c.factorization q % 3 ≠ 1)) ∧
    sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1) = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1)

/-- The cofactor reduction is lossless: `H2` is equivalent to the parent odd almost-perfect square target. -/
theorem cofactor_criterion :
    H2 ↔ OMA.R_Erdos470_erdos_470_parts_i_R1.H1 := by
  constructor
  · rintro ⟨c, p, e, hco, hp, hpo, hcop, he1, _, _, _, _, _, _, _, _, _, _, _, hbal_eq⟩
    have hc_pos : 0 < c := by obtain ⟨k, hk⟩ := hco; omega
    have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    refine ⟨c * p ^ e, by nlinarith, hco.mul hpo.pow, ?_⟩
    rw [← sigma_one_apply]
    have hgeo : sigma 1 (p ^ (2 * e)) * (p - 1) + 1 = p ^ (2 * e + 1) := by
      rw [sigma_one_apply_prime_pow hp]
      simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (2 * e + 1)
    have hsub : sigma 1 (p ^ (2 * e)) * (p - 1) = p ^ (2 * e + 1) - 1 := by omega
    have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
    have hsq_eq : (c * p ^ e) ^ 2 = c ^ 2 * p ^ (2 * e) := by ring
    have hsq_pos : 1 ≤ 2 * (c ^ 2 * p ^ (2 * e)) := by
      have : 0 < p ^ (2 * e) := pow_pos hp.pos _
      nlinarith
    have hmul_eq : (sigma 1 ((c * p ^ e) ^ 2) + 1) * (p - 1) = (2 * (c * p ^ e) ^ 2) * (p - 1) := by
      calc (sigma 1 ((c * p ^ e) ^ 2) + 1) * (p - 1)
          = sigma 1 (c ^ 2 * p ^ (2 * e)) * (p - 1) + (p - 1) := by rw [hsq_eq]; ring
        _ = (sigma 1 (c ^ 2) * sigma 1 (p ^ (2 * e))) * (p - 1) + (p - 1) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right (2 * e))]
        _ = sigma 1 (c ^ 2) * (sigma 1 (p ^ (2 * e)) * (p - 1)) + (p - 1) := by ring
        _ = sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1) + (p - 1) := by rw [hsub]
        _ = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) + (p - 1) := by rw [hbal_eq]
        _ = (2 * (c ^ 2 * p ^ (2 * e)) - 1 + 1) * (p - 1) := by ring
        _ = (2 * (c ^ 2 * p ^ (2 * e))) * (p - 1) := by rw [Nat.sub_add_cancel hsq_pos]
        _ = (2 * (c * p ^ e) ^ 2) * (p - 1) := by rw [← hsq_eq]
    exact Nat.eq_of_mul_eq_mul_right hpm1 hmul_eq
  · rintro ⟨t, ht, ho, hsum⟩
    have hbal : sigma 1 (t ^ 2) + 1 = 2 * t ^ 2 := by rwa [sigma_one_apply]
    have ht0 : t ≠ 0 := by omega
    have h5 : 5 ≤ t.primeFactors.card := almost_perfect_omega_ge_five ht ho hbal
    have hne : t.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := t.primeFactors.max' hne
    have hp_mem : p ∈ t.primeFactors := Finset.max'_mem t.primeFactors hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ t := Nat.dvd_of_mem_primeFactors hp_mem
    have hpo : Odd p := odd_divisor hp_dvd ho
    let e := t.factorization p
    have he1 : 1 ≤ e := hp.factorization_pos_of_dvd ht0 hp_dvd
    let c := t / p ^ e
    have hcpe : c * p ^ e = t := by
      rw [mul_comm]
      exact Nat.ordProj_mul_ordCompl_eq_self t p
    have hc_dvd : c ∣ t := ⟨p ^ e, hcpe.symm⟩
    have hco : Odd c := odd_divisor hc_dvd ho
    have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hco; omega
    have hcop : c.Coprime p := (Nat.coprime_ordCompl hp ht0).symm
    have hc_pf : c.primeFactors = t.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hq, hqc, _⟩
        refine ⟨?_, hq, hqc.trans hc_dvd, ht0⟩
        rintro rfl
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop.symm hqc
      · rintro ⟨hqne, hq, hqt, _⟩
        refine ⟨hq, ?_, hc0⟩
        have hcop_q : Nat.Coprime q (p ^ e) := ((Nat.coprime_primes hq hp).mpr hqne).pow_right e
        rw [← hcpe] at hqt
        exact hcop_q.dvd_of_dvd_mul_right hqt
    have hq_lt_p : ∀ q ∈ c.primeFactors, q < p := by
      intro q hq
      rw [hc_pf, Finset.mem_erase] at hq
      exact lt_of_le_of_ne (Finset.le_max' _ _ hq.2) hq.1
    have hc_card : 4 ≤ c.primeFactors.card := by
      rw [hc_pf, Finset.card_erase_of_mem hp_mem]; omega
    have hp_ne_three : p ≠ 3 := by
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < c.primeFactors.card by omega)
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqo := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hq) hco)
      have hq3 : 3 ≤ q := by have := hqp.two_le; omega
      have := hq_lt_p q hq
      omega
    have h3_iff : 3 ∣ c ↔ 3 ∣ t := by
      constructor
      · exact fun h => h.trans hc_dvd
      · intro h3t
        have h3mem : 3 ∈ c.primeFactors := by
          rw [hc_pf, Finset.mem_erase]
          exact ⟨hp_ne_three.symm, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3t, ht0⟩⟩
        exact Nat.dvd_of_mem_primeFactors h3mem
    have hc_not3 : ¬ 3 ∣ c → 6 ≤ c.primeFactors.card := by
      intro h3c
      have h7 := almost_perfect_not_three_omega_ge_seven ht ho (fun h => h3c (h3_iff.mpr h)) hbal
      rw [hc_pf, Finset.card_erase_of_mem hp_mem]; omega
    have hfac_eq : ∀ q, q ≠ p → c.factorization q = t.factorization q := by
      intro q hqp
      have htfac : t.factorization q = c.factorization q + (p ^ e).factorization q := by
        rw [← hcpe, Nat.factorization_mul hc0 (pow_ne_zero e hp.ne_zero), Finsupp.add_apply]
      have hpq : (p ^ e).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_apply,
            if_neg hqp.symm, smul_zero]
      omega
    have hnot105 : ¬ 105 ∣ c := fun h => almost_perfect_not_dvd_105 ht hbal (h.trans hc_dvd)
    have hnot195 : ¬ 195 ∣ c := fun h => almost_perfect_not_dvd_195 ht hbal (h.trans hc_dvd)
    have h165_c : 165 ∣ c → c.factorization 3 = 1 := by
      intro h165
      rw [hfac_eq 3 hp_ne_three.symm]
      exact almost_perfect_165_forces_v3_eq_one ht hbal (h165.trans hc_dvd)
    have ht2_eq : c ^ 2 * p ^ (2 * e) = t ^ 2 := by rw [← hcpe]; ring
    have hc2_def : sigma 1 (c ^ 2) < 2 * c ^ 2 :=
      all_divisors_deficient ht hbal ⟨p ^ (2 * e), ht2_eq.symm⟩
    have hbounds := prime_power_cofactor_bounds hp hpo (hcop.pow_left 2) (by omega : 2 ≤ 2 * e) hc2_def
      (by rw [ht2_eq]; exact hbal)
    have hsig_mul : sigma 1 (t ^ 2) = sigma 1 (c ^ 2) * sigma 1 (p ^ (2 * e)) := by
      rw [← ht2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right (2 * e))]
    have hc_cop_sig : c.Coprime (sigma 1 (c ^ 2)) :=
      ((gcd_sigma_almost_perfect hbal).coprime_dvd_left hc_dvd).coprime_dvd_right
        ⟨sigma 1 (p ^ (2 * e)), hsig_mul⟩
    have hmod3_c : 3 ∣ c →
        (p % 3 = 1 → e % 3 ≠ 1) ∧
        (∀ q ∈ c.primeFactors, q % 3 = 1 → c.factorization q % 3 ≠ 1) := by
      intro h3c
      have hm3 := (mod_three_structure ht (h3_iff.mp h3c) hbal).1
      refine ⟨fun hp1 => hm3 p hp_mem hp1, fun q hq hq1 => ?_⟩
      have hqt : q ∈ t.primeFactors := by rw [hc_pf] at hq; exact (Finset.mem_erase.mp hq).2
      rw [hfac_eq q (hq_lt_p q hq).ne]
      exact hm3 q hqt hq1
    have hbal_eq : sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1) = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) := by
      have hgeo : sigma 1 (p ^ (2 * e)) * (p - 1) + 1 = p ^ (2 * e + 1) := by
        rw [sigma_one_apply_prime_pow hp]
        simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (2 * e + 1)
      have hsub : p ^ (2 * e + 1) - 1 = sigma 1 (p ^ (2 * e)) * (p - 1) := by omega
      have hbal' : sigma 1 (t ^ 2) = 2 * (c ^ 2 * p ^ (2 * e)) - 1 := by omega
      calc sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1)
          = sigma 1 (c ^ 2) * (sigma 1 (p ^ (2 * e)) * (p - 1)) := by rw [hsub]
        _ = (sigma 1 (c ^ 2) * sigma 1 (p ^ (2 * e))) * (p - 1) := by ring
        _ = sigma 1 (t ^ 2) * (p - 1) := by rw [hsig_mul]
        _ = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) := by rw [hbal']
    exact ⟨c, p, e, hco, hp, hpo, hcop, he1, hq_lt_p, hc_card, hc_not3, hnot105, hnot195, h165_c,
      hc2_def, hbounds.2.1, hc_cop_sig, hbounds.2.2, hmod3_c, hbal_eq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R1.H1 := by
  intro recon hit
  obtain ⟨c, p, e, hco, hp, hpo, hcop, he1, _, _, _, _, _, _, _, _, _, _, _, hbal_eq⟩ := hit
  exact ⟨c * p ^ e, recon c p e hco hp hpo hcop he1 hbal_eq⟩

end OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1
