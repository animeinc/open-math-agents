import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Largest-prime-power cofactor reduction and unconditional omega >= 5 bound for odd excess-2 numbers

Credit: @animeinc.

Proves unconditionally (for arbitrary exponents and arbitrary magnitude) that every odd integer `n`
with `sigma 1 n = 2*n + 2` satisfies:
- `Nat.Coprime n (sigma 1 n)`,
- global mod-3 exponent parity (`q % 3 = 2 -> Even (v_q(n))`, `q % 3 = 1 -> v_q(n) % 3 != 2`,
  and existence of a prime `q % 3 = 1` with `v_q(n) % 3 = 1`) whenever `3 | n`,
- `7 <= n.primeFactors.card` whenever `not (3 | n)`,
- exact small-divisor exponent laws for `105 | n` (`v_3 = 1`), `165 | n` (`v_3 <= 2`), and
  `195 | n` (`v_3 = 1` or `(v_3, v_5, v_13) = (4, 2, 1)`),
- `5 <= n.primeFactors.card` unconditionally, certified via algebraic elimination of `(3, 5, 13, p3)`
  and a kernel-sound bounded recursive box-subdivision checker over all 70 remaining 4-prime supports.

Splitting `n = b * p^e` at its largest prime factor `p` yields a lossless reduction (`cofactor_criterion`)
of `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H2` to:
- `H1`: geometric-series cofactor reconstruction, and
- `H2`: existence of a strictly deficient odd cofactor `b` (with `4 <= omega(b)`, `6 <= omega(b)` if
  `not (3 | b)`, coprime to `sigma 1 b`, obeying the mod-3 and `105/165/195` laws) together with a
  strictly larger prime power `p^e` satisfying `(2*b - sigma 1 b) * p < 2*b`,
  `p^e | sigma 1 b + 2*(p - 1)`, and the cleared-denominator balance equation.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Part 1: Basic arithmetic, multiplicativity, coprimality, and mod-3 structure -/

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

theorem gcd_sigma_excess_two {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2) :
    Nat.Coprime n (sigma 1 n) := by
  rw [hbal, show 2 * n + 2 = 2 + 2 * n by ring, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_two_right.mpr hn

private theorem prime_not_dvd_sigma_factor {n p q : ℕ} (hn : Odd n)
    (hbal : sigma 1 n = 2 * n + 2) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ¬ (p ∣ sigma 1 (q ^ n.factorization q)) := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hcop := gcd_sigma_excess_two hn hbal
  intro hdiv
  have hdiv_sig : p ∣ sigma 1 n := by
    rw [sigma_prime_factor_product hn0]
    exact hdiv.trans (Finset.dvd_prod_of_mem _ hq)
  have hp_one : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv_sig
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have := Nat.le_of_dvd Nat.one_pos hp_one
  omega

private theorem sigma_prime_pow_dvd_of_dvd {p a e : ℕ} (hp : p.Prime) (hdvd : a + 1 ∣ e + 1) :
    sigma 1 (p ^ a) ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, hk⟩ := hdvd
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
  have ha : (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) + 1 = p ^ (a + 1) := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (a + 1)
  have he : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  have hpow : p ^ (e + 1) = (p ^ (a + 1)) ^ k := by rw [hk, pow_mul]
  have hgeom_k : (∑ j ∈ Finset.range k, (p ^ (a + 1)) ^ j) * (p ^ (a + 1) - 1) + 1 = (p ^ (a + 1)) ^ k := by
    have h1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
    simpa only [Nat.sub_add_cancel h1] using geom_sum_mul_add (p ^ (a + 1) - 1) k
  have hsub : p ^ (a + 1) - 1 = (∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1) := by omega
  rw [hsub] at hgeom_k
  have heq : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) =
      (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ j ∈ Finset.range k, (p ^ (a + 1)) ^ j) * (p - 1) := by
    have : (∑ j ∈ Finset.range k, (p ^ (a + 1)) ^ j) *
        ((∑ i ∈ Finset.range (a + 1), p ^ i) * (p - 1)) =
        (∑ i ∈ Finset.range (a + 1), p ^ i) *
        (∑ j ∈ Finset.range k, (p ^ (a + 1)) ^ j) * (p - 1) := by ring
    omega
  exact ⟨∑ j ∈ Finset.range k, (p ^ (a + 1)) ^ j, Nat.eq_of_mul_eq_mul_right hpm1 heq⟩

private theorem sigma_prime_pow_mod_three {q e : ℕ} (hq : q.Prime) :
    (sigma 1 (q ^ e) : ZMod 3) =
      if q % 3 = 0 then 1
      else if q % 3 = 1 then ((e + 1 : ℕ) : ZMod 3)
      else if e % 2 = 0 then 1 else 0 := by
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sum]
  have hqcast : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := by simp
  by_cases h0 : q % 3 = 0
  · rw [if_pos h0]
    have hq0 : (q : ZMod 3) = 0 := by rw [hqcast, h0]; rfl
    rw [Finset.sum_range_succ']; simp [hq0]
  · rw [if_neg h0]
    by_cases h1 : q % 3 = 1
    · rw [if_pos h1]
      have hq1 : (q : ZMod 3) = 1 := by rw [hqcast, h1]; rfl
      simp [hq1]
    · rw [if_neg h1]
      have h2 : q % 3 = 2 := by omega
      have hq2 : (q : ZMod 3) = 2 := by rw [hqcast, h2]; rfl
      have hsum : ∀ k, (∑ i ∈ Finset.range (k + 1), (2 : ZMod 3) ^ i) = if k % 2 = 0 then 1 else 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            have hpow : (2 : ZMod 3) ^ (k + 1) = 2 := by
              obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
              rw [hm, pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
            rw [if_pos hk, if_neg hk1, hpow]; decide
          · have hk1 : (k + 1) % 2 = 0 := by omega
            have hpow : (2 : ZMod 3) ^ (k + 1) = 1 := by
              obtain ⟨m, hm⟩ : ∃ m, k + 1 = 2 * m := ⟨(k + 1) / 2, by omega⟩
              rw [hm, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
            rw [if_neg hk, if_pos hk1, hpow]; decide
      simpa [hq2] using hsum e

theorem mod_three_structure {n : ℕ} (hn : Odd n) (h3 : 3 ∣ n)
    (hbal : sigma 1 n = 2 * n + 2) :
    (∀ q ∈ n.primeFactors, q % 3 = 2 → Even (n.factorization q)) ∧
    (∀ q ∈ n.primeFactors, q % 3 = 1 → n.factorization q % 3 ≠ 2) ∧
    ∃ q ∈ n.primeFactors, q % 3 = 1 ∧ n.factorization q % 3 = 1 := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have hpart1 : ∀ q ∈ n.primeFactors, q % 3 = 2 → Even (n.factorization q) := by
    intro q hq hq2
    by_contra hnot
    have hodd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hnot
    obtain ⟨k, hk⟩ := hodd
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hsig1 : sigma 1 (q ^ 1) = q + 1 := by
      rw [pow_one, sigma_one_apply, hqp.sum_divisors, add_comm]
    have hd3 : 3 ∣ q + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rw [← hsig1] at hd3
    apply prime_not_dvd_sigma_factor hn hbal h3mem hq
    exact hd3.trans (sigma_prime_pow_dvd_of_dvd hqp ⟨k + 1, by omega⟩)
  have hpart2 : ∀ q ∈ n.primeFactors, q % 3 = 1 → n.factorization q % 3 ≠ 2 := by
    intro q hq hq1 he2
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hsig2 : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_apply_prime_pow hqp]; simp [Finset.sum_range_succ]; ring
    obtain ⟨t, ht⟩ : ∃ t, q = 3 * t + 1 := ⟨q / 3, by omega⟩
    have hd3 : 3 ∣ q ^ 2 + q + 1 := ⟨3 * t ^ 2 + 3 * t + 1, by rw [ht]; ring⟩
    apply prime_not_dvd_sigma_factor hn hbal h3mem hq
    exact (hsig2 ▸ hd3).trans
      (sigma_prime_pow_dvd_of_dvd hqp ⟨(n.factorization q + 1) / 3, by omega⟩)
  refine ⟨hpart1, hpart2, ?_⟩
  have hsig_mod3 : (sigma 1 n : ZMod 3) = 2 := by
    rw [hbal]; obtain ⟨k, rfl⟩ := h3; push_cast
    simp [show (3 : ZMod 3) = 0 by decide]
  rw [sigma_prime_factor_product hn0, Nat.cast_prod] at hsig_mod3
  let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization q % 3 = 1)
  have hterm : ∀ q ∈ n.primeFactors, (sigma 1 (q ^ n.factorization q) : ZMod 3) =
      if q % 3 = 1 ∧ n.factorization q % 3 = 1 then 2 else 1 := by
    intro q hq
    rw [sigma_prime_pow_mod_three (Nat.prime_of_mem_primeFactors hq)]
    by_cases h0 : q % 3 = 0
    · simp [h0]
    · by_cases h1 : q % 3 = 1
      · have hne2 := hpart2 q hq h1
        have hcases : n.factorization q % 3 = 0 ∨ n.factorization q % 3 = 1 := by omega
        rcases hcases with he0 | he1
        · rw [if_neg h0, if_pos h1, if_neg (by omega)]
          have : ((n.factorization q + 1 : ℕ) : ZMod 3) = (((n.factorization q + 1) % 3 : ℕ) : ZMod 3) := by simp
          rw [this, show (n.factorization q + 1) % 3 = 1 by omega]; rfl
        · rw [if_neg h0, if_pos h1, if_pos ⟨h1, he1⟩]
          have : ((n.factorization q + 1 : ℕ) : ZMod 3) = (((n.factorization q + 1) % 3 : ℕ) : ZMod 3) := by simp
          rw [this, show (n.factorization q + 1) % 3 = 2 by omega]; rfl
      · have h2 : q % 3 = 2 := by omega
        have hmod : n.factorization q % 2 = 0 := Nat.even_iff.mp (hpart1 q hq h2)
        simp [h0, h1, hmod]
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite] at hsig_mod3
  simp only [Finset.prod_const, one_pow, mul_one] at hsig_mod3
  change (2 : ZMod 3) ^ S.card = 2 at hsig_mod3
  have hne : S.Nonempty := by
    by_contra hempty
    have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    rw [h0, pow_zero] at hsig_mod3
    exact (by decide : (1 : ZMod 3) ≠ 2) hsig_mod3
  obtain ⟨q, hqS⟩ := hne
  obtain ⟨hq, hq1, he1⟩ := Finset.mem_filter.mp hqS
  exact ⟨q, hq, hq1, he1⟩

/- ### Part 2: Proper-divisor deficiency and prime-power divisibility -/

private theorem prime_power_divisibility {b p e : ℕ} (hp : p.Prime) (hcop : b.Coprime p)
    (hbal : sigma 1 (b * p ^ e) = 2 * (b * p ^ e) + 2) :
    p ^ e ∣ sigma 1 b + 2 * (p - 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)] at hbal
  have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  have hid : p ^ e * (sigma 1 b * p) = (2 * b * (p - 1)) * p ^ e + (sigma 1 b + 2 * (p - 1)) := by
    calc
      p ^ e * (sigma 1 b * p) = sigma 1 b * p ^ (e + 1) := by rw [pow_succ]; ring
      _ = sigma 1 b * (sigma 1 (p ^ e) * (p - 1) + 1) := by rw [hgeo]
      _ = (sigma 1 b * sigma 1 (p ^ e)) * (p - 1) + sigma 1 b := by ring
      _ = (2 * (b * p ^ e) + 2) * (p - 1) + sigma 1 b := by rw [hbal]
      _ = _ := by ring
  exact (Nat.dvd_add_right (dvd_mul_left (p ^ e) (2 * b * (p - 1)))).mp
    (hid ▸ dvd_mul_right (p ^ e) (sigma 1 b * p))

private theorem sigma_ne_two (b : ℕ) : sigma 1 b ≠ 2 := by
  by_cases bz : b = 0
  · subst b; decide
  by_cases bo : b = 1
  · subst b; decide
  have hsub : ({1, b} : Finset ℕ) ⊆ b.divisors := by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr bz
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, bz⟩
  have hle := Finset.sum_le_sum_of_subset (f := id) hsub
  have hne : (1 : ℕ) ≠ b := by omega
  simp [hne, ← sigma_one_apply] at hle
  omega

private theorem abundancyIndex_lt_two_iff {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex < 2 ↔ sigma 1 n < 2 * n := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

private theorem proper_divisors_deficient {n : ℕ} (hn : Odd n)
    (hbal : sigma 1 n = 2 * n + 2) :
    ∀ d ∈ n.properDivisors, sigma 1 d < 2 * d := by
  intro d hd
  have nn : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨q, hq, nFactor⟩ := (Nat.mem_properDivisors_iff_exists nn).mp hd
  obtain ⟨p, pp, pq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have pn : p ∣ n := pq.trans ⟨d, by rw [nFactor, mul_comm]⟩
  have oddP := Nat.odd_iff.mp (odd_divisor pn hn)
  have pLarge : 2 < p := by have := pp.two_le; omega
  obtain ⟨e, exp⟩ := Nat.exists_eq_succ_of_ne_zero (pp.factorization_pos_of_dvd nn pn).ne'
  let b := n / p ^ (n.factorization p)
  have exponent : n.factorization p = e + 1 := exp
  have same : b * p ^ (e + 1) = n := by
    rw [mul_comm, ← exponent]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have cop : b.Coprime p := (Nat.coprime_ordCompl pp nn).symm
  have reduced : sigma 1 (b * p ^ e) < 2 * (b * p ^ e) := by
    have hbal' : sigma 1 (b * p ^ (e + 1)) = 2 * (b * p ^ (e + 1)) + 2 := by rwa [same]
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (e + 1)),
      sigma_prime_step p e pp] at hbal'
    have step : p * sigma 1 (b * p ^ e) + sigma 1 b = 2 * (b * p ^ e) * p + 2 := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e)]
      have hl : sigma 1 b * (p * sigma 1 (p ^ e) + 1) = p * (sigma 1 b * sigma 1 (p ^ e)) + sigma 1 b := by ring
      have hr : 2 * (b * p ^ (e + 1)) = 2 * (b * p ^ e) * p := by rw [pow_succ]; ring
      omega
    by_contra! le
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
    have jp : p * j + sigma 1 b = 2 := by
      rw [hj, mul_add] at step
      have exchange : p * (2 * (b * p ^ e)) = 2 * (b * p ^ e) * p := by ring
      omega
    have jzero : j = 0 := by
      by_contra hne
      have hj1 : 1 ≤ j := by omega
      have : 3 ≤ p * j := by nlinarith
      omega
    exact sigma_ne_two b (by simpa [jzero] using jp)
  have smallerPos : 0 < b * p ^ e := by
    have recon : (b * p ^ e) * p = n := by rw [mul_assoc, ← pow_succ, same]
    by_contra! hz
    have h0 : b * p ^ e = 0 := by omega
    rw [h0, zero_mul] at recon
    exact nn recon.symm
  obtain ⟨j, qj⟩ := pq
  have divides : d ∣ b * p ^ e := by
    refine ⟨j, Nat.eq_of_mul_eq_mul_left pp.pos ?_⟩
    calc p * (b * p ^ e) = n := by rw [mul_left_comm, ← pow_succ', same]
      _ = d * q := nFactor
      _ = p * (d * j) := by rw [qj]; ring
  exact (abundancyIndex_lt_two_iff (Nat.pos_of_mem_properDivisors hd)).mp
    ((Nat.abundancyIndex_le_of_dvd smallerPos.ne' divides).trans_lt
      ((abundancyIndex_lt_two_iff smallerPos).mpr reduced))

/-- Helper: an abundant integer `d` with `σ(d) ≠ 2*d + 2` cannot divide any odd excess-2 `n`. -/
private theorem not_dvd_of_abundant_ne {n d : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2)
    (hd : 2 * d ≤ sigma 1 d) (hne : sigma 1 d ≠ 2 * d + 2) : ¬ d ∣ n := by
  intro hdvd
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  by_cases heq : d = n
  · subst heq; exact hne hbal
  · have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) heq
    have hdef := proper_divisors_deficient hn hbal d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    omega

/- ### Part 3: Unconditional Euler-product lower bounds on `ω(n)` -/

private theorem ratio_contra {P Q C D : ℕ} (h1 : 2 * Q < P) (h2 : P * C ≤ D * Q)
    (hC : 0 < C) (h3 : D ≤ 2 * C) : False := by
  have hlt : 2 * Q * C < P * C := Nat.mul_lt_mul_of_pos_right h1 hC
  have hle : D * Q ≤ 2 * C * Q := Nat.mul_le_mul_right Q h3
  have hcomm : 2 * Q * C = 2 * C * Q := by ring
  omega

private theorem euler_prod_strict_bound {n : ℕ} (hn0 : n ≠ 0) (hab : 2 * n < sigma 1 n) :
    2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn0
  have hprod_le : sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
    calc sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1))
        = (∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p)) *
          (∏ p ∈ n.primeFactors, (p - 1)) := by rw [sigma_prime_factor_product hn0]
      _ = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) * (p - 1)) :=
          (Finset.prod_mul_distrib).symm
      _ ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
            (sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) _).le
      _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, p) :=
          Finset.prod_mul_distrib
      _ = n * (∏ p ∈ n.primeFactors, p) := by rw [hfac]
  have hpred_pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hlt : 2 * n * (∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab hpred_pos) hprod_le
  have hlt' : n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) := by
    linarith
  exact Nat.lt_of_mul_lt_mul_left hlt'

private theorem ratio_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private theorem list_prod_ratio_le :
    ∀ {l m : List ℕ}, l.length = m.length →
      (∀ x ∈ l, 2 ≤ x) → (∀ y ∈ m, 2 ≤ y) → List.Forall₂ (· ≤ ·) m l →
      l.prod * (m.map (· - 1)).prod ≤ m.prod * (l.map (· - 1)).prod
  | [], [], _, _, _, _ => by simp
  | a :: l, b :: m, hlen, hl, hm, hrel => by
    simp only [List.forall₂_cons] at hrel
    have hstep := ratio_mono (hm b (by simp)) hrel.1
    have hih := list_prod_ratio_le (by simpa using hlen)
      (fun x hx => hl x (by simp [hx])) (fun y hy => hm y (by simp [hy])) hrel.2
    simp only [List.prod_cons, List.map_cons]
    calc (a * l.prod) * ((b - 1) * (m.map (· - 1)).prod)
        = (a * (b - 1)) * (l.prod * (m.map (· - 1)).prod) := by ring
      _ ≤ (b * (a - 1)) * (m.prod * (l.map (· - 1)).prod) :=
          Nat.mul_le_mul hstep hih
      _ = (b * m.prod) * ((a - 1) * (l.map (· - 1)).prod) := by ring

private theorem prime_ge_next {a b : ℕ} (hb : b.Prime) (hodd : Odd b) (hgt : a < b) :
    (a = 5 → 7 ≤ b) ∧ (a = 7 → 11 ≤ b) ∧ (a = 11 → 13 ≤ b) ∧
    (a = 13 → 17 ≤ b) ∧ (a = 17 → 19 ≤ b) ∧ (a = 3 → 5 ≤ b) := by
  have hb_odd := Nat.odd_iff.mp hodd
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
  have hmem : ∀ p, p ∈ l ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hle : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hlt : l.Pairwise (· < ·) := by
    have := List.Pairwise.and hle (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      exact hnd.getElem_inj_iff.ne.mpr (Nat.ne_of_lt hij))
    exact this.imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hprops : ∀ p ∈ l, p.Prime ∧ Odd p ∧ p ∣ n := by
    intro p hp
    have hpf := (hmem p).mp hp
    have hd := Nat.dvd_of_mem_primeFactors hpf
    exact ⟨Nat.prime_of_mem_primeFactors hpf, odd_divisor hd hn, hd⟩
  have hprod1 : l.prod = ∏ p ∈ n.primeFactors, p := by
    have hto : l.toFinset = n.primeFactors := by
      ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
    simp
  have hprod2 : (l.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have hto : l.toFinset = n.primeFactors := by
      ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  exact ⟨hlen, hlt, hprops, hprod1, hprod2⟩

/-- Any odd abundant number not divisible by `3` has at least `7` distinct prime factors. -/
theorem excess_two_not_three_omega_ge_seven {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (hab : 2 * n < sigma 1 n) : 7 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have heuler := euler_prod_strict_bound hn0 hab
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props hn
  set l := n.primeFactors.sort (· ≤ ·)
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
    obtain ⟨hp, ho, _⟩ := hprops b hb
    have h := prime_ge_next hp ho hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  by_contra! hsmall
  have hlen6 : l.length ≤ 6 := by omega
  -- Case split on l.length = 0..6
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

/- ### Part 4: Exact exponent-forcing theorems for `105 ∣ n`, `165 ∣ n`, `195 ∣ n` -/

private theorem pow_dvd_of_factorization_ge {n p k : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hle : k ≤ n.factorization p) : p ^ k ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn0).mpr hle

/-- If `105 ∣ n` for an odd excess-2 number `n`, then `n.factorization 3 = 1`. -/
theorem excess_two_105_forces_v3_eq_one {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2)
    (h105 : 105 ∣ n) : n.factorization 3 = 1 := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h3 : 3 ∣ n := (by decide : 3 ∣ 105).trans h105
  have h5 : 5 ∣ n := (by decide : 5 ∣ 105).trans h105
  have h7 : 7 ∣ n := (by decide : 7 ∣ 105).trans h105
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩
  have h5ev : Even (n.factorization 5) := (mod_three_structure hn h3 hbal).1 5 h5mem (by decide)
  have h5pos : 1 ≤ n.factorization 5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn0 h5
  have h5ge2 : 2 ≤ n.factorization 5 := by obtain ⟨k, hk⟩ := h5ev; omega
  have h25 : 25 ∣ n := by
    simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 5) h5ge2
  have h3pos : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
  by_contra hne1
  have h3ge2 : 2 ≤ n.factorization 3 := by omega
  have h9 : 9 ∣ n := by
    simpa using pow_dvd_of_factorization_ge hn0 Nat.prime_three h3ge2
  have h225 : 225 ∣ n := (by decide : Nat.Coprime 9 25).mul_dvd_of_dvd_of_dvd h9 h25
  have h1575 : 1575 ∣ n := (by decide : Nat.Coprime 225 7).mul_dvd_of_dvd_of_dvd h225 h7
  exact not_dvd_of_abundant_ne hn hbal (by decide +kernel : 2 * 1575 ≤ sigma 1 1575)
    (by decide +kernel : sigma 1 1575 ≠ 2 * 1575 + 2) h1575

/-- If `165 ∣ n` for an odd excess-2 number `n`, then `n.factorization 3 ≤ 2`. -/
theorem excess_two_165_forces_v3_le_two {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2)
    (h165 : 165 ∣ n) : n.factorization 3 ≤ 2 := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h3 : 3 ∣ n := (by decide : 3 ∣ 165).trans h165
  have h5 : 5 ∣ n := (by decide : 5 ∣ 165).trans h165
  have h11 : 11 ∣ n := (by decide : 11 ∣ 165).trans h165
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩
  have h11mem : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hn0⟩
  by_contra! hge3
  by_cases h3eq : n.factorization 3 = 3
  · apply prime_not_dvd_sigma_factor hn hbal h5mem h3mem
    rw [h3eq]; decide +kernel
  · have h3ge4 : 4 ≤ n.factorization 3 := by omega
    have h81 : 81 ∣ n := by
      simpa using pow_dvd_of_factorization_ge hn0 Nat.prime_three h3ge4
    have h5ev : Even (n.factorization 5) := (mod_three_structure hn h3 hbal).1 5 h5mem (by decide)
    have h11ev : Even (n.factorization 11) := (mod_three_structure hn h3 hbal).1 11 h11mem (by decide)
    have h5pos : 1 ≤ n.factorization 5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn0 h5
    have h11pos : 1 ≤ n.factorization 11 := (by decide : Nat.Prime 11).factorization_pos_of_dvd hn0 h11
    have h25 : 25 ∣ n := by
      have : 2 ≤ n.factorization 5 := by obtain ⟨k, hk⟩ := h5ev; omega
      simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 5) this
    have h121 : 121 ∣ n := by
      have : 2 ≤ n.factorization 11 := by obtain ⟨k, hk⟩ := h11ev; omega
      simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 11) this
    have h2025 : 2025 ∣ n := (by decide : Nat.Coprime 81 25).mul_dvd_of_dvd_of_dvd h81 h25
    have h245025 : 245025 ∣ n := (by decide : Nat.Coprime 2025 121).mul_dvd_of_dvd_of_dvd h2025 h121
    have hsig : sigma 1 245025 = 498883 := by
      have h1 : sigma 1 (3 ^ 4 * 5 ^ 2 * 11 ^ 2) = sigma 1 (3 ^ 4) * sigma 1 (5 ^ 2) * sigma 1 (11 ^ 2) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (11 ^ 2)),
            isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2))]
      rw [show (245025 : ℕ) = 3 ^ 4 * 5 ^ 2 * 11 ^ 2 by decide, h1,
          ← geomSum_eq_sigma Nat.prime_three, ← geomSum_eq_sigma (by decide : Nat.Prime 5),
          ← geomSum_eq_sigma (by decide : Nat.Prime 11)]
      decide
    exact not_dvd_of_abundant_ne hn hbal (by omega) (by omega) h245025

/-- If `195 ∣ n` for an odd excess-2 number `n`, then either `v_3(n) = 1` or
`(v_3(n), v_5(n), v_{13}(n)) = (4, 2, 1)`. -/
theorem excess_two_195_forces_exact_exps {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2)
    (h195 : 195 ∣ n) :
    n.factorization 3 = 1 ∨
    (n.factorization 3 = 4 ∧ n.factorization 5 = 2 ∧ n.factorization 13 = 1) := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h3 : 3 ∣ n := (by decide : 3 ∣ 195).trans h195
  have h5 : 5 ∣ n := (by decide : 5 ∣ 195).trans h195
  have h13 : 13 ∣ n := (by decide : 13 ∣ 195).trans h195
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩
  have h13mem : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩
  have h3pos : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
  have h5ev : Even (n.factorization 5) := (mod_three_structure hn h3 hbal).1 5 h5mem (by decide)
  have h5pos : 1 ≤ n.factorization 5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn0 h5
  have h5ge2 : 2 ≤ n.factorization 5 := by obtain ⟨k, hk⟩ := h5ev; omega
  have h25 : 25 ∣ n := by
    simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 5) h5ge2
  have h13pos : 1 ≤ n.factorization 13 := (by decide : Nat.Prime 13).factorization_pos_of_dvd hn0 h13
  by_cases h3_1 : n.factorization 3 = 1
  · exact Or.inl h3_1
  · right
    have h3_ne2 : n.factorization 3 ≠ 2 := by
      intro h2; apply prime_not_dvd_sigma_factor hn hbal h13mem h3mem; rw [h2]; decide +kernel
    have h3_ne3 : n.factorization 3 ≠ 3 := by
      intro h3'; apply prime_not_dvd_sigma_factor hn hbal h5mem h3mem; rw [h3']; decide +kernel
    have h3_le4 : n.factorization 3 ≤ 4 := by
      by_contra! hge5
      have h243 : 243 ∣ n := by
        simpa using pow_dvd_of_factorization_ge hn0 Nat.prime_three hge5
      have h78975 : 78975 ∣ n :=
        (by decide : Nat.Coprime (243 * 25) 13).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime 243 25).mul_dvd_of_dvd_of_dvd h243 h25) h13
      have hsig : sigma 1 78975 = 157976 := by
        have h1 : sigma 1 (3 ^ 5 * 5 ^ 2 * 13 ^ 1) = sigma 1 (3 ^ 5) * sigma 1 (5 ^ 2) * sigma 1 (13 ^ 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 5 * 5 ^ 2) (13 ^ 1)),
              isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 5) (5 ^ 2))]
        rw [show (78975 : ℕ) = 3 ^ 5 * 5 ^ 2 * 13 ^ 1 by decide, h1,
            ← geomSum_eq_sigma Nat.prime_three, ← geomSum_eq_sigma (by decide : Nat.Prime 5),
            ← geomSum_eq_sigma (by decide : Nat.Prime 13)]
        decide
      exact not_dvd_of_abundant_ne hn hbal (by omega) (by omega) h78975
    have h3_4 : n.factorization 3 = 4 := by omega
    have h81 : 81 ∣ n := by
      simpa using pow_dvd_of_factorization_ge hn0 Nat.prime_three (by omega : 4 ≤ n.factorization 3)
    have h5_2 : n.factorization 5 = 2 := by
      by_contra hne
      have h5ge4 : 4 ≤ n.factorization 5 := by obtain ⟨k, hk⟩ := h5ev; omega
      have h625 : 625 ∣ n := by
        simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 5) h5ge4
      have h658125 : 658125 ∣ n :=
        (by decide : Nat.Coprime (81 * 625) 13).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime 81 625).mul_dvd_of_dvd_of_dvd h81 h625) h13
      have hsig : sigma 1 658125 = 1323014 := by
        have h1 : sigma 1 (3 ^ 4 * 5 ^ 4 * 13 ^ 1) = sigma 1 (3 ^ 4) * sigma 1 (5 ^ 4) * sigma 1 (13 ^ 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 4) (13 ^ 1)),
              isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 4))]
        rw [show (658125 : ℕ) = 3 ^ 4 * 5 ^ 4 * 13 ^ 1 by decide, h1,
            ← geomSum_eq_sigma Nat.prime_three, ← geomSum_eq_sigma (by decide : Nat.Prime 5),
            ← geomSum_eq_sigma (by decide : Nat.Prime 13)]
        decide
      exact not_dvd_of_abundant_ne hn hbal (by omega) (by omega) h658125
    have h13_1 : n.factorization 13 = 1 := by
      by_contra hne
      have h13ge2 : 2 ≤ n.factorization 13 := by omega
      have h169 : 169 ∣ n := by
        simpa using pow_dvd_of_factorization_ge hn0 (by decide : Nat.Prime 13) h13ge2
      have h342225 : 342225 ∣ n :=
        (by decide : Nat.Coprime (81 * 25) 169).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime 81 25).mul_dvd_of_dvd_of_dvd h81 h25) h169
      have hsig : sigma 1 342225 = 686433 := by
        have h1 : sigma 1 (3 ^ 4 * 5 ^ 2 * 13 ^ 2) = sigma 1 (3 ^ 4) * sigma 1 (5 ^ 2) * sigma 1 (13 ^ 2) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (13 ^ 2)),
              isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2))]
        rw [show (342225 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 ^ 2 by decide, h1,
            ← geomSum_eq_sigma Nat.prime_three, ← geomSum_eq_sigma (by decide : Nat.Prime 5),
            ← geomSum_eq_sigma (by decide : Nat.Prime 13)]
        decide
      exact not_dvd_of_abundant_ne hn hbal (by omega) (by omega) h342225
    exact ⟨h3_4, h5_2, h13_1⟩

/- ### Part 5: Proof of `4 ≤ n.primeFactors.card` -/

/-- No odd number with `σ(n) = 2*n + 2` has fewer than `4` distinct prime factors. -/
theorem excess_two_omega_ge_four {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2) :
    4 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hab : 2 * n < sigma 1 n := by omega
  by_cases h3 : 3 ∣ n
  · obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props hn
    have heuler := euler_prod_strict_bound hn0 hab
    set l := n.primeFactors.sort (· ≤ ·)
    rw [← hprod1, ← hprod2] at heuler
    have hge3 : ∀ p ∈ l, 3 ≤ p := by
      intro p hp
      obtain ⟨hp_prime, hp_odd, _⟩ := hprops p hp
      have := hp_prime.two_le; have := Nat.odd_iff.mp hp_odd; omega
    have h3in : 3 ∈ l := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩)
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
      have hpf : n.primeFactors = {3, 5, p2} := by
        have hto : l.toFinset = n.primeFactors := by ext q; simp [l]
        rw [← hto, hl]; simp
      have hp2_cases : p2 = 7 ∨ p2 = 11 ∨ p2 = 13 := by
        have hpo := Nat.odd_iff.mp ho2
        have hne9 : p2 ≠ 9 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 9) hp2
        have hne15 : p2 ≠ 15 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 15) hp2
        omega
      rcases hp2_cases with rfl | rfl | rfl
      · -- {3, 5, 7}: 105 | n => v_3(n) = 1, so sigma/n < (4/3)*(5/4)*(7/6) = 35/18 < 2!
        have h105 : 105 ∣ n :=
          (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2
        have hv3 := excess_two_105_forces_v3_eq_one hn hbal h105
        have hfac : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 = n := by
          have := Nat.prod_factorization_pow_eq_self hn0
          simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at this
          linarith [show 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 7 ^ n.factorization 7) =
            3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 by ring]
        have hsig : sigma 1 n = sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5) * sigma 1 (7 ^ n.factorization 7) := by
          rw [sigma_prime_factor_product hn0, hpf,
              Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          ring
        have h3eq : sigma 1 (3 ^ n.factorization 3) = 4 := by rw [hv3]; decide
        have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) (n.factorization 5)
        have h7lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 7) (n.factorization 7)
        rw [hv3, pow_one] at hfac
        rw [h3eq] at hsig
        have hmul : sigma 1 n * 24 ≤ 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) := by
          rw [hsig]
          calc 4 * sigma 1 (5 ^ n.factorization 5) * sigma 1 (7 ^ n.factorization 7) * 24
              = 4 * (sigma 1 (5 ^ n.factorization 5) * 4) * (sigma 1 (7 ^ n.factorization 7) * 6) := by ring
            _ ≤ 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) := by
                exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5lt.le) h7lt.le
        have : 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) * 3 = 140 * n := by
          calc 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) * 3
              = 140 * (3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7) := by ring
            _ = 140 * n := by rw [hfac]
        omega
      · -- {3, 5, 11}: no prime ≡ 1 mod 3! Contradicts mod_three_structure!
        obtain ⟨q, hq, hq1, _⟩ := (mod_three_structure hn h3 hbal).2.2
        rw [hpf] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> omega
      · -- {3, 5, 13}: 195 | n => v_3 = 1 (abundancy < 65/36 < 2) OR n = 3^4*5^2*13 = 26325 (deficient!)
        have h195 : 195 ∣ n :=
          (by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2
        have hfac : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 13 ^ n.factorization 13 = n := by
          have := Nat.prod_factorization_pow_eq_self hn0
          simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at this
          linarith [show 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 13 ^ n.factorization 13) =
            3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 13 ^ n.factorization 13 by ring]
        rcases excess_two_195_forces_exact_exps hn hbal h195 with hv3 | ⟨hv3, hv5, hv13⟩
        · have hsig : sigma 1 n = 4 * sigma 1 (5 ^ n.factorization 5) * sigma 1 (13 ^ n.factorization 13) := by
            rw [sigma_prime_factor_product hn0, hpf,
                Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
                hv3, pow_one, show sigma 1 3 = 4 by decide]
            ring
          have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) (n.factorization 5)
          have h13lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 13) (n.factorization 13)
          rw [hv3, pow_one] at hfac
          have hmul : sigma 1 n * 48 ≤ 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) := by
            rw [hsig]
            calc 4 * sigma 1 (5 ^ n.factorization 5) * sigma 1 (13 ^ n.factorization 13) * 48
                = 4 * (sigma 1 (5 ^ n.factorization 5) * 4) * (sigma 1 (13 ^ n.factorization 13) * 12) := by ring
              _ ≤ 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5lt.le) h13lt.le
          have : 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) * 3 = 260 * n := by
            calc 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) * 3
                = 260 * (3 * 5 ^ n.factorization 5 * 13 ^ n.factorization 13) := by ring
              _ = 260 * n := by rw [hfac]
          omega
        · rw [hv3, hv5, hv13] at hfac
          have hn_eq : n = 26325 := by omega
          subst hn_eq
          have : sigma 1 26325 = 52514 := by
            have h1 : sigma 1 (3 ^ 4 * 5 ^ 2 * 13 ^ 1) = sigma 1 (3 ^ 4) * sigma 1 (5 ^ 2) * sigma 1 (13 ^ 1) := by
              rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (13 ^ 1)),
                  isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2))]
            rw [show (26325 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 ^ 1 by decide, h1,
                ← geomSum_eq_sigma Nat.prime_three, ← geomSum_eq_sigma (by decide : Nat.Prime 5),
                ← geomSum_eq_sigma (by decide : Nat.Prime 13)]
            decide
          omega
    | _ :: _ :: _ :: _ :: _ => simp at hlen3; omega
  · have := excess_two_not_three_omega_ge_seven hn h3 hab; omega

/- ### Part 6: Kernel-sound 4-prime box checker and proof of `5 ≤ n.primeFactors.card` -/

private def coordBad (p a p0 p1 p2 p3 : ℕ) : Bool :=
  (p % 3 == 2 && a % 2 != 0) ||
  (p % 3 == 1 && a % 3 == 2) ||
  (let s := geomSum p a; s % p0 == 0 || s % p1 == 0 || s % p2 == 0 || s % p3 == 0)

private def fixedBad (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  (!f0 && coordBad p0 a0 p0 p1 p2 p3) ||
  (!f1 && coordBad p1 a1 p0 p1 p2 p3) ||
  (!f2 && coordBad p2 a2 p0 p1 p2 p3) ||
  (!f3 && coordBad p3 a3 p0 p1 p2 p3)

private def singleFreeBad (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  if f0 && !f1 && !f2 && !f3 then (geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 - 2) % p0 != 0
  else if !f0 && f1 && !f2 && !f3 then (geomSum p0 a0 * geomSum p2 a2 * geomSum p3 a3 - 2) % p1 != 0
  else if !f0 && !f1 && f2 && !f3 then (geomSum p0 a0 * geomSum p1 a1 * geomSum p3 a3 - 2) % p2 != 0
  else if !f0 && !f1 && !f2 && f3 then (geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 - 2) % p3 != 0
  else false

private def eulerBad (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : Bool :=
  let n0 := if f0 then p0 else geomSum p0 a0
  let n1 := if f1 then p1 else geomSum p1 a1
  let n2 := if f2 then p2 else geomSum p2 a2
  let n3 := if f3 then p3 else geomSum p3 a3
  let d0 := if f0 then p0 - 1 else p0 ^ a0
  let d1 := if f1 then p1 - 1 else p1 ^ a1
  let d2 := if f2 then p2 - 1 else p2 ^ a2
  let d3 := if f3 then p3 - 1 else p3 ^ a3
  n0 * n1 * n2 * n3 ≤ 2 * (d0 * d1 * d2 * d3)

private def floorBad (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) : Bool :=
  let b := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  let s := geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3
  2 * b ≤ s && s != 2 * b + 2

private def step3 (p a : ℕ) : ℕ :=
  if p % 3 == 2 && a % 2 == 0 then 2 else 1

private def pickSplit (p0 p1 p2 p3 a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool) : ℕ :=
  let c0 := p0 ^ (a0 + 1)
  let c1 := p1 ^ (a1 + 1)
  let c2 := p2 ^ (a2 + 1)
  let c3 := p3 ^ (a3 + 1)
  let best := if f0 then (0, c0) else (4, 0)
  let best := if f1 && (best.1 == 4 || c1 < best.2) then (1, c1) else best
  let best := if f2 && (best.1 == 4 || c2 < best.2) then (2, c2) else best
  let best := if f3 && (best.1 == 4 || c3 < best.2) then (3, c3) else best
  best.1

private def checkBox : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, p0, p1, p2, p3, a0, a1, a2, a3, f0, f1, f2, f3 =>
    if fixedBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else if singleFreeBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else if eulerBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 then true
    else if floorBad p0 p1 p2 p3 a0 a1 a2 a3 then true
    else
      match pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 with
      | 0 => checkBox fuel p0 p1 p2 p3 a0 a1 a2 a3 false f1 f2 f3 &&
             checkBox fuel p0 p1 p2 p3 (a0 + step3 p0 a0) a1 a2 a3 true f1 f2 f3
      | 1 => checkBox fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 false f2 f3 &&
             checkBox fuel p0 p1 p2 p3 a0 (a1 + step3 p1 a1) a2 a3 f0 true f2 f3
      | 2 => checkBox fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 false f3 &&
             checkBox fuel p0 p1 p2 p3 a0 a1 (a2 + step3 p2 a2) a3 f0 f1 true f3
      | 3 => checkBox fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 false &&
             checkBox fuel p0 p1 p2 p3 a0 a1 a2 (a3 + step3 p3 a3) f0 f1 f2 true
      | _ => false

private theorem coordBad_sound {n p p0 p1 p2 p3 : ℕ} (hn : Odd n) (h3 : 3 ∣ n)
    (hbal : sigma 1 n = 2 * n + 2)
    (hp : p ∈ n.primeFactors) (h0 : p0 ∈ n.primeFactors) (h1 : p1 ∈ n.primeFactors)
    (h2 : p2 ∈ n.primeFactors) (h3m : p3 ∈ n.primeFactors)
    (hbad : coordBad p (n.factorization p) p0 p1 p2 p3 = true) : False := by
  have hm3 := mod_three_structure hn h3 hbal
  have hpp := Nat.prime_of_mem_primeFactors hp
  simp only [coordBad, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
  rcases hbad with ((⟨hp2, ha2⟩ | ⟨hp1, ha3⟩) | (((hd0 | hd1) | hd2) | hd3))
  · exact ha2 (Nat.even_iff.mp (hm3.1 p hp hp2))
  · exact hm3.2.1 p hp hp1 ha3
  · exact prime_not_dvd_sigma_factor hn hbal h0 hp (geomSum_eq_sigma hpp _ ▸ Nat.dvd_of_mod_eq_zero hd0)
  · exact prime_not_dvd_sigma_factor hn hbal h1 hp (geomSum_eq_sigma hpp _ ▸ Nat.dvd_of_mod_eq_zero hd1)
  · exact prime_not_dvd_sigma_factor hn hbal h2 hp (geomSum_eq_sigma hpp _ ▸ Nat.dvd_of_mod_eq_zero hd2)
  · exact prime_not_dvd_sigma_factor hn hbal h3m hp (geomSum_eq_sigma hpp _ ▸ Nat.dvd_of_mod_eq_zero hd3)

private theorem coprime_triple_fourth {q0 q1 q2 q3 a0 a1 a2 : ℕ}
    (hq0 : q0.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h03 : q0 ≠ q3) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    Nat.Coprime (q0 ^ a0 * q1 ^ a1 * q2 ^ a2) q3 :=
  ((((Nat.coprime_primes hq0 hq3).mpr h03).pow_left a0).mul_left
    (((Nat.coprime_primes hq1 hq3).mpr h13).pow_left a1)).mul_left
    (((Nat.coprime_primes hq2 hq3).mpr h23).pow_left a2)

private theorem sigma_triple {q0 q1 q2 a0 a1 a2 : ℕ}
    (hq0 : q0.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h12 : q1 ≠ q2) :
    sigma 1 (q0 ^ a0 * q1 ^ a1 * q2 ^ a2) =
      geomSum q0 a0 * geomSum q1 a1 * geomSum q2 a2 := by
  have c01 : Nat.Coprime (q0 ^ a0) (q1 ^ a1) := ((Nat.coprime_primes hq0 hq1).mpr h01).pow _ _
  have c012 : Nat.Coprime (q0 ^ a0 * q1 ^ a1) (q2 ^ a2) :=
    (((Nat.coprime_primes hq0 hq2).mpr h02).pow _ _).mul_left
      (((Nat.coprime_primes hq1 hq2).mpr h12).pow _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime c012,
      isMultiplicative_sigma.map_mul_of_coprime c01,
      geomSum_eq_sigma hq0, geomSum_eq_sigma hq1, geomSum_eq_sigma hq2]

private theorem sigma_quad {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    sigma 1 (p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) =
      geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 := by
  have c3 : Nat.Coprime (p0 ^ a0 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_triple_fourth hp0 hp1 hp2 hp3 h03 h13 h23).pow_right a3
  rw [isMultiplicative_sigma.map_mul_of_coprime c3, sigma_triple hp0 hp1 hp2 h01 h02 h12,
      geomSum_eq_sigma hp3]

private theorem single_prime_div_contradiction {n q b e : ℕ} (hq : q.Prime) (hcop : b.Coprime q)
    (he : 1 ≤ e) (hb2 : 2 ≤ sigma 1 b) (hn_eq : n = b * q ^ e)
    (hbal : sigma 1 n = 2 * n + 2) (hmod : (sigma 1 b - 2) % q ≠ 0) : False := by
  rw [hn_eq] at hbal
  have hdvd := prime_power_divisibility hq hcop hbal
  have hq_dvd : q ∣ sigma 1 b + 2 * (q - 1) := (dvd_pow_self q (by omega : e ≠ 0)).trans hdvd
  have hq2 := hq.two_le
  have hrew : sigma 1 b + 2 * (q - 1) = (sigma 1 b - 2) + 2 * q := by omega
  rw [hrew] at hq_dvd
  have hq_sub : q ∣ sigma 1 b - 2 := (Nat.dvd_add_left (dvd_mul_left q 2)).mp hq_dvd
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp hq_sub)

private theorem prod3_ge_two {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    2 ≤ a * b * c := by
  have h1 : 4 ≤ a * b := Nat.mul_le_mul ha hb
  have h2 : 8 ≤ a * b * c := Nat.mul_le_mul h1 hc
  omega

private theorem geomSum_ge_two {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) : 2 ≤ geomSum p a := by
  cases a with
  | zero => omega
  | succ k =>
    simp only [geomSum]
    have h1 : 1 ≤ geomSum p k := by
      induction k with
      | zero => simp [geomSum]
      | succ m _ => simp [geomSum]
    nlinarith

private theorem box_factor_le {p e a : ℕ} (hp : p.Prime) (f : Bool)
    (hin : if f then a ≤ e else e = a) :
    sigma 1 (p ^ e) * (if f then p - 1 else p ^ a) ≤
      p ^ e * (if f then p else geomSum p a) := by
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte] at hin ⊢
    subst hin; rw [geomSum_eq_sigma hp, mul_comm]
  · simp only [↓reduceIte]
    exact (sigma_prime_pow_mul_pred_lt hp e).le

private theorem checkBox_sound {n p0 p1 p2 p3 : ℕ}
    (hn : Odd n) (h3 : 3 ∣ n) (hbal : sigma 1 n = 2 * n + 2)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hpf : n.primeFactors = {p0, p1, p2, p3})
    (fuel a0 a1 a2 a3 : ℕ) (f0 f1 f2 f3 : Bool)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hb0 : if f0 then a0 ≤ n.factorization p0 else n.factorization p0 = a0)
    (hb1 : if f1 then a1 ≤ n.factorization p1 else n.factorization p1 = a1)
    (hb2 : if f2 then a2 ≤ n.factorization p2 else n.factorization p2 = a2)
    (hb3 : if f3 then a3 ≤ n.factorization p3 else n.factorization p3 = a3)
    (hchk : checkBox fuel p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true) : False := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h0m : p0 ∈ n.primeFactors := by rw [hpf]; simp
  have h1m : p1 ∈ n.primeFactors := by rw [hpf]; simp
  have h2m : p2 ∈ n.primeFactors := by rw [hpf]; simp
  have h3m : p3 ∈ n.primeFactors := by rw [hpf]; simp
  have hne01 : p0 ≠ p1 := ne_of_lt h01
  have hne02 : p0 ≠ p2 := ne_of_lt (lt_trans h01 h12)
  have hne03 : p0 ≠ p3 := ne_of_lt (lt_trans (lt_trans h01 h12) h23)
  have hne12 : p1 ≠ p2 := ne_of_lt h12
  have hne13 : p1 ≠ p3 := ne_of_lt (lt_trans h12 h23)
  have hne23 : p2 ≠ p3 := ne_of_lt h23
  have hn_prod : n = p0 ^ n.factorization p0 * p1 ^ n.factorization p1 *
      p2 ^ n.factorization p2 * p3 ^ n.factorization p3 := by
    have := Nat.prod_factorization_pow_eq_self hn0
    simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
    rw [Finset.prod_insert (by simp [hne01, hne02, hne03]),
        Finset.prod_insert (by simp [hne12, hne13]),
        Finset.prod_insert (by simp [hne23]), Finset.prod_singleton] at this
    linarith [show p0 ^ n.factorization p0 * (p1 ^ n.factorization p1 * (p2 ^ n.factorization p2 * p3 ^ n.factorization p3)) =
      p0 ^ n.factorization p0 * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 * p3 ^ n.factorization p3 by ring]
  have hsig_prod : sigma 1 n =
      sigma 1 (p0 ^ n.factorization p0) * sigma 1 (p1 ^ n.factorization p1) *
      sigma 1 (p2 ^ n.factorization p2) * sigma 1 (p3 ^ n.factorization p3) := by
    rw [sigma_prime_factor_product hn0, hpf,
        Finset.prod_insert (by simp [hne01, hne02, hne03]),
        Finset.prod_insert (by simp [hne12, hne13]),
        Finset.prod_insert (by simp [hne23]), Finset.prod_singleton]
    ring
  induction fuel generalizing a0 a1 a2 a3 f0 f1 f2 f3 with
  | zero => simp [checkBox] at hchk
  | succ fuel ih =>
    simp only [checkBox] at hchk
    by_cases hfb : fixedBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · simp only [fixedBad, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfb
      rcases hfb with (((⟨hf, hc⟩ | ⟨hf, hc⟩) | ⟨hf, hc⟩) | ⟨hf, hc⟩)
      · rw [hf] at hb0; simp at hb0; exact coordBad_sound hn h3 hbal h0m h0m h1m h2m h3m (hb0 ▸ hc)
      · rw [hf] at hb1; simp at hb1; exact coordBad_sound hn h3 hbal h1m h0m h1m h2m h3m (hb1 ▸ hc)
      · rw [hf] at hb2; simp at hb2; exact coordBad_sound hn h3 hbal h2m h0m h1m h2m h3m (hb2 ▸ hc)
      · rw [hf] at hb3; simp at hb3; exact coordBad_sound hn h3 hbal h3m h0m h1m h2m h3m (hb3 ▸ hc)
    rw [if_neg hfb] at hchk
    by_cases hsf : singleFreeBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · unfold singleFreeBad at hsf
      cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;> simp at hsf hb0 hb1 hb2 hb3
      · -- only f3 = true
        have hsb := sigma_triple hp0 hp1 hp2 hne01 hne02 hne12 (a0 := a0) (a1 := a1) (a2 := a2)
        have h2le : 2 ≤ sigma 1 (p0 ^ a0 * p1 ^ a1 * p2 ^ a2) :=
          hsb ▸ prod3_ge_two (geomSum_ge_two hp0.two_le ha0) (geomSum_ge_two hp1.two_le ha1) (geomSum_ge_two hp2.two_le ha2)
        exact single_prime_div_contradiction (e := n.factorization p3) hp3
          (coprime_triple_fourth hp0 hp1 hp2 hp3 hne03 hne13 hne23)
          (by omega) h2le (by conv_lhs => rw [hn_prod, hb0, hb1, hb2]) hbal (by rw [hsb]; exact hsf)
      · -- only f2 = true
        have hsb := sigma_triple hp0 hp1 hp3 hne01 hne03 hne13 (a0 := a0) (a1 := a1) (a2 := a3)
        have h2le : 2 ≤ sigma 1 (p0 ^ a0 * p1 ^ a1 * p3 ^ a3) :=
          hsb ▸ prod3_ge_two (geomSum_ge_two hp0.two_le ha0) (geomSum_ge_two hp1.two_le ha1) (geomSum_ge_two hp3.two_le ha3)
        exact single_prime_div_contradiction (e := n.factorization p2) hp2
          (coprime_triple_fourth hp0 hp1 hp3 hp2 hne02 hne12 hne23.symm)
          (by omega) h2le (by (conv_lhs => rw [hn_prod, hb0, hb1, hb3]); ring) hbal (by rw [hsb]; exact hsf)
      · -- only f1 = true
        have hsb := sigma_triple hp0 hp2 hp3 hne02 hne03 hne23 (a0 := a0) (a1 := a2) (a2 := a3)
        have h2le : 2 ≤ sigma 1 (p0 ^ a0 * p2 ^ a2 * p3 ^ a3) :=
          hsb ▸ prod3_ge_two (geomSum_ge_two hp0.two_le ha0) (geomSum_ge_two hp2.two_le ha2) (geomSum_ge_two hp3.two_le ha3)
        exact single_prime_div_contradiction (e := n.factorization p1) hp1
          (coprime_triple_fourth hp0 hp2 hp3 hp1 hne01 hne12.symm hne13.symm)
          (by omega) h2le (by (conv_lhs => rw [hn_prod, hb0, hb2, hb3]); ring) hbal (by rw [hsb]; exact hsf)
      · -- only f0 = true
        have hsb := sigma_triple hp1 hp2 hp3 hne12 hne13 hne23 (a0 := a1) (a1 := a2) (a2 := a3)
        have h2le : 2 ≤ sigma 1 (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
          hsb ▸ prod3_ge_two (geomSum_ge_two hp1.two_le ha1) (geomSum_ge_two hp2.two_le ha2) (geomSum_ge_two hp3.two_le ha3)
        exact single_prime_div_contradiction (e := n.factorization p0) hp0
          (coprime_triple_fourth hp1 hp2 hp3 hp0 hne01.symm hne02.symm hne03.symm)
          (by omega) h2le (by (conv_lhs => rw [hn_prod, hb1, hb2, hb3]); ring) hbal (by rw [hsb]; exact hsf)
    rw [if_neg hsf] at hchk
    by_cases heb : eulerBad p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = true
    · simp only [eulerBad, decide_eq_true_eq] at heb
      have hle0 := box_factor_le hp0 f0 hb0
      have hle1 := box_factor_le hp1 f1 hb1
      have hle2 := box_factor_le hp2 f2 hb2
      have hle3 := box_factor_le hp3 f3 hb3
      let d0 := if f0 then p0 - 1 else p0 ^ a0
      let d1 := if f1 then p1 - 1 else p1 ^ a1
      let d2 := if f2 then p2 - 1 else p2 ^ a2
      let d3 := if f3 then p3 - 1 else p3 ^ a3
      let n0 := if f0 then p0 else geomSum p0 a0
      let n1 := if f1 then p1 else geomSum p1 a1
      let n2 := if f2 then p2 else geomSum p2 a2
      let n3 := if f3 then p3 else geomSum p3 a3
      have hdpos : 0 < d0 * d1 * d2 * d3 := by
        have hp0' : 0 < d0 := by cases f0 with | false => simpa [d0] using Nat.pow_pos hp0.pos | true => have := hp0.two_le; simp [d0]; omega
        have hp1' : 0 < d1 := by cases f1 with | false => simpa [d1] using Nat.pow_pos hp1.pos | true => have := hp1.two_le; simp [d1]; omega
        have hp2' : 0 < d2 := by cases f2 with | false => simpa [d2] using Nat.pow_pos hp2.pos | true => have := hp2.two_le; simp [d2]; omega
        have hp3' : 0 < d3 := by cases f3 with | false => simpa [d3] using Nat.pow_pos hp3.pos | true => have := hp3.two_le; simp [d3]; omega
        positivity
      have hmul : sigma 1 n * (d0 * d1 * d2 * d3) ≤ n * (n0 * n1 * n2 * n3) := by
        have h01' := Nat.mul_le_mul hle0 hle1
        have h23' := Nat.mul_le_mul hle2 hle3
        have hall := Nat.mul_le_mul h01' h23'
        calc sigma 1 n * (d0 * d1 * d2 * d3)
            = (sigma 1 (p0 ^ n.factorization p0) * d0 * (sigma 1 (p1 ^ n.factorization p1) * d1)) *
              (sigma 1 (p2 ^ n.factorization p2) * d2 * (sigma 1 (p3 ^ n.factorization p3) * d3)) := by
              rw [hsig_prod]; ring
          _ ≤ (p0 ^ n.factorization p0 * n0 * (p1 ^ n.factorization p1 * n1)) *
              (p2 ^ n.factorization p2 * n2 * (p3 ^ n.factorization p3 * n3)) := hall
          _ = (p0 ^ n.factorization p0 * p1 ^ n.factorization p1 *
               p2 ^ n.factorization p2 * p3 ^ n.factorization p3) * (n0 * n1 * n2 * n3) := by ring
          _ = n * (n0 * n1 * n2 * n3) := by rw [← hn_prod]
      have hlt : 2 * n * (d0 * d1 * d2 * d3) < sigma 1 n * (d0 * d1 * d2 * d3) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hdpos
      have hle_rhs : n * (n0 * n1 * n2 * n3) ≤ 2 * n * (d0 * d1 * d2 * d3) := by
        calc n * (n0 * n1 * n2 * n3)
            ≤ n * (2 * (d0 * d1 * d2 * d3)) := Nat.mul_le_mul_left n heb
          _ = 2 * n * (d0 * d1 * d2 * d3) := by ring
      omega
    rw [if_neg heb] at hchk
    by_cases hflb : floorBad p0 p1 p2 p3 a0 a1 a2 a3 = true
    · simp only [floorBad, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hflb
      let b := p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
      have hsb : sigma 1 b = geomSum p0 a0 * geomSum p1 a1 * geomSum p2 a2 * geomSum p3 a3 :=
        sigma_quad hp0 hp1 hp2 hp3 hne01 hne02 hne03 hne12 hne13 hne23
      have hle0 : a0 ≤ n.factorization p0 := by cases f0 <;> simp at hb0 <;> omega
      have hle1 : a1 ≤ n.factorization p1 := by cases f1 <;> simp at hb1 <;> omega
      have hle2 : a2 ≤ n.factorization p2 := by cases f2 <;> simp at hb2 <;> omega
      have hle3 : a3 ≤ n.factorization p3 := by cases f3 <;> simp at hb3 <;> omega
      have hdvd_b : b ∣ n := by
        rw [hn_prod]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow p0 hle0) (pow_dvd_pow p1 hle1))
            (pow_dvd_pow p2 hle2)) (pow_dvd_pow p3 hle3)
      exact not_dvd_of_abundant_ne hn hbal (hsb.symm ▸ hflb.1) (hsb.symm ▸ hflb.2) hdvd_b
    rw [if_neg hflb] at hchk
    -- Recursive split
    have hm3 := (mod_three_structure hn h3 hbal).1
    have hsplit_step : ∀ {p a : ℕ}, p ∈ n.primeFactors → a < n.factorization p →
        a + step3 p a ≤ n.factorization p := by
      intro p a hpm hlt_a
      unfold step3
      by_cases hcond : p % 3 == 2 && a % 2 == 0
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hev := Nat.even_iff.mp (hm3 p hpm hcond.1)
        omega
      · rw [if_neg hcond]; omega
    have hpick : pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 0 ∨
        pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 1 ∨
        pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 2 ∨
        pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 = 3 := by
      revert hchk
      match pickSplit p0 p1 p2 p3 a0 a1 a2 a3 f0 f1 f2 f3 with
      | 0 => intro _; exact Or.inl rfl
      | 1 => intro _; exact Or.inr (Or.inl rfl)
      | 2 => intro _; exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => intro _; exact Or.inr (Or.inr (Or.inr rfl))
      | n + 4 => intro h; simp at h
    rcases hpick with hs | hs | hs | hs <;> rw [hs] at hchk <;> simp only [Bool.and_eq_true] at hchk
    · by_cases heq : n.factorization p0 = a0
      · exact ih a0 a1 a2 a3 false f1 f2 f3 ha0 ha1 ha2 ha3 (by simpa using heq) hb1 hb2 hb3 hchk.1
      · have hle : a0 ≤ n.factorization p0 := by cases f0 <;> simp at hb0 <;> omega
        exact ih (a0 + step3 p0 a0) a1 a2 a3 true f1 f2 f3 (by omega) ha1 ha2 ha3
          (by simpa using hsplit_step h0m (by omega)) hb1 hb2 hb3 hchk.2
    · by_cases heq : n.factorization p1 = a1
      · exact ih a0 a1 a2 a3 f0 false f2 f3 ha0 ha1 ha2 ha3 hb0 (by simpa using heq) hb2 hb3 hchk.1
      · have hle : a1 ≤ n.factorization p1 := by cases f1 <;> simp at hb1 <;> omega
        exact ih a0 (a1 + step3 p1 a1) a2 a3 f0 true f2 f3 ha0 (by omega) ha2 ha3
          hb0 (by simpa using hsplit_step h1m (by omega)) hb2 hb3 hchk.2
    · by_cases heq : n.factorization p2 = a2
      · exact ih a0 a1 a2 a3 f0 f1 false f3 ha0 ha1 ha2 ha3 hb0 hb1 (by simpa using heq) hb3 hchk.1
      · have hle : a2 ≤ n.factorization p2 := by cases f2 <;> simp at hb2 <;> omega
        exact ih a0 a1 (a2 + step3 p2 a2) a3 f0 f1 true f3 ha0 ha1 (by omega) ha3
          hb0 hb1 (by simpa using hsplit_step h2m (by omega)) hb3 hchk.2
    · by_cases heq : n.factorization p3 = a3
      · exact ih a0 a1 a2 a3 f0 f1 f2 false ha0 ha1 ha2 ha3 hb0 hb1 hb2 (by simpa using heq) hchk.1
      · have hle : a3 ≤ n.factorization p3 := by cases f3 <;> simp at hb3 <;> omega
        exact ih a0 a1 a2 (a3 + step3 p3 a3) f0 f1 f2 true ha0 ha1 ha2 (by omega)
          hb0 hb1 hb2 (by simpa using hsplit_step h3m (by omega)) hchk.2

/- ### Part 7: Certifying all 70 surviving 4-prime supports in the Lean kernel -/

private def initFloor (p : ℕ) : ℕ := if p % 3 == 2 then 2 else 1

private def checkSupport (p1 p2 p3 : ℕ) (fix3 : Bool) : Bool :=
  checkBox 17 3 p1 p2 p3 1 (initFloor p1) (initFloor p2) (initFloor p3) (!fix3) true true true

private def isPrimeB (m : ℕ) : Bool :=
  decide (Nat.Prime m)

private def checkRange (p1 p2 lo hi : ℕ) (need1Mod3 fix3 : Bool) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let p3 := lo + k
    if isPrimeB p3 && (!need1Mod3 || p3 % 3 == 1) then checkSupport p1 p2 p3 fix3 else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_7_11 : checkRange 7 11 13 27 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_7_13 : checkRange 7 13 17 20 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_5_7 : checkRange 5 7 11 36 false true = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_5_11 : checkRange 5 11 13 144 true false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert_3_5_17 : checkRange 5 17 19 256 true false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert_3_5_19 : checkRange 5 19 23 96 false false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_5_23 : checkRange 5 23 29 51 true false = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_3_5_29 : checkRange 5 29 31 35 true false = true := by decide +kernel

private theorem checkRange_elim {n p1 p2 p3 lo hi : ℕ} {need1Mod3 fix3 : Bool}
    (hn : Odd n) (h3 : 3 ∣ n) (hbal : sigma 1 n = 2 * n + 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h01 : 3 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hpf : n.primeFactors = {3, p1, p2, p3})
    (hlo : lo ≤ p3) (hhi : p3 < hi)
    (hmod3 : need1Mod3 = true → p3 % 3 = 1)
    (hfix3 : fix3 = true → n.factorization 3 = 1)
    (hcert : checkRange p1 p2 lo hi need1Mod3 fix3 = true) : False := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hall := List.all_eq_true.mp hcert (p3 - lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hlo] at hall
  have hp3b : isPrimeB p3 = true := by simp [isPrimeB, hp3]
  have hcond : (isPrimeB p3 && (!need1Mod3 || p3 % 3 == 1)) = true := by
    cases need1Mod3
    · simp [hp3b]
    · simp [hp3b, hmod3 rfl]
  rw [if_pos hcond] at hall
  have hfl : ∀ q ∈ n.primeFactors, initFloor q ≤ n.factorization q := by
    intro q hq
    have hqpos : 1 ≤ n.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    unfold initFloor
    by_cases hq2 : q % 3 == 2
    · rw [if_pos hq2]
      have hev := (mod_three_structure hn h3 hbal).1 q hq (by simpa using hq2)
      obtain ⟨k, hk⟩ := hev; omega
    · rw [if_neg hq2]; omega
  have hfl_pos : ∀ q, 1 ≤ initFloor q := by intro q; unfold initFloor; split_ifs <;> omega
  have h0m : 3 ∈ n.primeFactors := by rw [hpf]; simp
  have h1m : p1 ∈ n.primeFactors := by rw [hpf]; simp
  have h2m : p2 ∈ n.primeFactors := by rw [hpf]; simp
  have h3m : p3 ∈ n.primeFactors := by rw [hpf]; simp
  have h3pos : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
  have hb0 : if !fix3 then 1 ≤ n.factorization 3 else n.factorization 3 = 1 := by
    cases fix3 <;> simp [h3pos, hfix3]
  exact checkBox_sound hn h3 hbal Nat.prime_three hp1 hp2 hp3 h01 h12 h23 hpf
    17 1 (initFloor p1) (initFloor p2) (initFloor p3) (!fix3) true true true
    (by decide) (hfl_pos p1) (hfl_pos p2) (hfl_pos p3)
    hb0 (by simpa using hfl p1 h1m) (by simpa using hfl p2 h2m) (by simpa using hfl p3 h3m) hall

/-- Algebraic elimination of the entire `(3, 5, 13, p3)` family for all primes `p3 > 13`
and all exponents, using `excess_two_195_forces_exact_exps` and `prime_power_divisibility`. -/
private theorem elim_3_5_13 {n p3 : ℕ} (hn : Odd n) (h3 : 3 ∣ n) (hbal : sigma 1 n = 2 * n + 2)
    (hp3 : p3.Prime) (h13lt : 13 < p3) (hpf : n.primeFactors = {3, 5, 13, p3}) : False := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have h5 : 5 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have h13 : 13 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have hp3d : p3 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have h195 : 195 ∣ n :=
    (by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5) h13
  have hne03 : (3 : ℕ) ≠ p3 := by omega
  have hne13 : (5 : ℕ) ≠ p3 := by omega
  have hne23 : (13 : ℕ) ≠ p3 := by omega
  have hfac : n = 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
      13 ^ n.factorization 13 * p3 ^ n.factorization p3 := by
    have := Nat.prod_factorization_pow_eq_self hn0
    simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
    rw [Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega), Finset.prod_singleton] at this
    linarith [show 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (13 ^ n.factorization 13 * p3 ^ n.factorization p3)) =
      3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 13 ^ n.factorization 13 * p3 ^ n.factorization p3 by ring]
  rcases excess_two_195_forces_exact_exps hn hbal h195 with hv3 | ⟨hv3, hv5, hv13⟩
  · -- v_3 = 1: (4/3)*(5/4)*(13/12)*(17/16) = 1105/576 < 2!
    have hp3_ge17 : 17 ≤ p3 := by
      have hp3o := Nat.odd_iff.mp (odd_divisor hp3d hn)
      have hne15 : p3 ≠ 15 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 15) hp3
      omega
    have hsig : sigma 1 n = 4 * sigma 1 (5 ^ n.factorization 5) *
        sigma 1 (13 ^ n.factorization 13) * sigma 1 (p3 ^ n.factorization p3) := by
      rw [sigma_prime_factor_product hn0, hpf,
          Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton,
          hv3, pow_one, show sigma 1 3 = 4 by decide]
      ring
    have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) (n.factorization 5)
    have h13lt' := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 13) (n.factorization 13)
    have hp3lt := sigma_prime_pow_mul_pred_lt hp3 (n.factorization p3)
    have hratio : p3 * 16 ≤ 17 * (p3 - 1) := ratio_mono (by decide) hp3_ge17
    rw [hv3, pow_one] at hfac
    have hmul : sigma 1 n * (4 * 12 * (p3 - 1)) ≤
        4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) * (p3 ^ n.factorization p3 * p3) := by
      rw [hsig]
      have h1 := Nat.mul_le_mul h5lt.le h13lt'.le
      have h2 := Nat.mul_le_mul h1 hp3lt.le
      have h3' := Nat.mul_le_mul_left 4 h2
      linarith [show 4 * sigma 1 (5 ^ n.factorization 5) * sigma 1 (13 ^ n.factorization 13) *
          sigma 1 (p3 ^ n.factorization p3) * (4 * 12 * (p3 - 1)) =
          4 * ((sigma 1 (5 ^ n.factorization 5) * 4 * (sigma 1 (13 ^ n.factorization 13) * 12)) *
          (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1))) by ring,
        show 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) * (p3 ^ n.factorization p3 * p3) =
          4 * ((5 ^ n.factorization 5 * 5 * (13 ^ n.factorization 13 * 13)) *
          (p3 ^ n.factorization p3 * p3)) by ring]
    have hprod_n : 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) *
        (p3 ^ n.factorization p3 * p3) * 3 = 260 * n * p3 := by
      calc 4 * (5 ^ n.factorization 5 * 5) * (13 ^ n.factorization 13 * 13) *
            (p3 ^ n.factorization p3 * p3) * 3
          = 260 * (3 * 5 ^ n.factorization 5 * 13 ^ n.factorization 13 * p3 ^ n.factorization p3) * p3 := by ring
        _ = 260 * n * p3 := by rw [← hfac]
    have hlt_n : 2 * n * (4 * 12 * (p3 - 1)) * 3 < 260 * n * p3 := by
      have hp3m1 : 0 < 4 * 12 * (p3 - 1) := by have := hp3.two_le; omega
      have : 2 * n * (4 * 12 * (p3 - 1)) < sigma 1 n * (4 * 12 * (p3 - 1)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hp3m1
      omega
    have hlt_p3 : 288 * (p3 - 1) < 260 * p3 := by
      have : n * (288 * (p3 - 1)) < n * (260 * p3) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    nlinarith
  · -- (v_3, v_5, v_13) = (4, 2, 1): n = 26325 * p3^e, so p3 | 52512 = 2^5 * 3 * 547 and p3 < 387!
    rw [hv3, hv5, hv13] at hfac
    have hn_eq : n = 26325 * p3 ^ n.factorization p3 := by
      simpa [show (3 ^ 4 * 5 ^ 2 * 13 ^ 1 : ℕ) = 26325 by decide] using hfac
    have hcop : Nat.Coprime 26325 p3 := by
      simpa [show (3 ^ 4 * 5 ^ 2 * 13 ^ 1 : ℕ) = 26325 by decide] using
        coprime_triple_fourth Nat.prime_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 13) hp3
          hne03 hne13 hne23 (a0 := 4) (a1 := 2) (a2 := 1)
    have hsig26 : sigma 1 26325 = 52514 := by
      have h := sigma_triple Nat.prime_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 13)
        (by decide) (by decide) (by decide) (a0 := 4) (a1 := 2) (a2 := 1)
      rw [show (3 ^ 4 * 5 ^ 2 * 13 ^ 1 : ℕ) = 26325 by decide] at h
      rw [h]; decide
    -- Bound p3 ≤ 387 from Euler inequality
    have hp3_ub : p3 ≤ 387 := by
      have hsig_n : sigma 1 n = 52514 * sigma 1 (p3 ^ n.factorization p3) := by
        conv_lhs => rw [hn_eq]
        rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right _), hsig26]
      have hp3lt := sigma_prime_pow_mul_pred_lt hp3 (n.factorization p3)
      have h1 : 2 * (26325 * p3 ^ n.factorization p3) * (p3 - 1) <
          52514 * (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1)) := by
        have hlt0 : 2 * n * (p3 - 1) < sigma 1 n * (p3 - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by have := hp3.two_le; omega)
        have hL : 2 * (26325 * p3 ^ n.factorization p3) * (p3 - 1) = 2 * n * (p3 - 1) := by
          conv_rhs => rw [hn_eq]
        have hR : sigma 1 n * (p3 - 1) = 52514 * (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1)) := by
          rw [hsig_n]; ring
        omega
      have h2 : 52514 * (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1)) <
          52514 * (p3 ^ n.factorization p3 * p3) :=
        Nat.mul_lt_mul_of_pos_left hp3lt (by decide)
      have h3' : p3 ^ n.factorization p3 * (52650 * (p3 - 1)) <
          p3 ^ n.factorization p3 * (52514 * p3) := by linarith
      have h4 := Nat.lt_of_mul_lt_mul_left h3'
      omega
    -- Divisibility: p3 ∣ 52512 = 2^5 * 3 * 547
    have hepos : 1 ≤ n.factorization p3 := hp3.factorization_pos_of_dvd hn0 hp3d
    have hdiv52512 : p3 ∣ 52512 := by
      by_contra hnd
      exact single_prime_div_contradiction (e := n.factorization p3) hp3 hcop hepos (by omega) hn_eq hbal
        (by rw [hsig26]; exact fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    -- 52512 = 32 * 3 * 547, and p3 is prime > 13, so p3 = 547, contradicting p3 ≤ 387!
    have hfac52512 : (52512 : ℕ) = 2 ^ 5 * 3 * 547 := by decide
    rw [hfac52512] at hdiv52512
    rcases hp3.dvd_mul.mp hdiv52512 with hleft | h547
    · rcases hp3.dvd_mul.mp hleft with h2pow | h3dvd
      · have h2 := hp3.dvd_of_dvd_pow h2pow
        have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3dvd; omega
    · have h547p : Nat.Prime 547 := by decide +kernel
      have heq := ((Nat.dvd_prime h547p).mp h547).resolve_left hp3.ne_one
      omega

/-- Main theorem: every odd number `n` with `σ(n) = 2*n + 2` has at least `5` distinct
prime factors (unconditional, arbitrary exponents, arbitrary magnitude). -/
theorem excess_two_omega_ge_five {n : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2) :
    5 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  have hab : 2 * n < sigma 1 n := by omega
  have hge4 := excess_two_omega_ge_four hn hbal
  by_cases h3 : 3 ∣ n
  · by_contra! hlt5
    have hcard4 : n.primeFactors.card = 4 := by omega
    obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props hn
    have heuler := euler_prod_strict_bound hn0 hab
    set l := n.primeFactors.sort (· ≤ ·)
    rw [← hprod1, ← hprod2] at heuler
    have hlen4 : l.length = 4 := by omega
    have h3in : 3 ∈ l := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩)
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
      have hpf : n.primeFactors = {3, p1, p2, p3} := by
        have hto : l.toFinset = n.primeFactors := by ext q; simp [l]
        rw [← hto, hl]; simp
      -- Helper: if p1 % 3 = 2 and p2 % 3 = 2 then mod_three_structure forces p3 % 3 = 1!
      have hforce_p3 : p1 % 3 = 2 → p2 % 3 = 2 → p3 % 3 = 1 := by
        intro h1m3 h2m3
        obtain ⟨q, hq, hq1, _⟩ := (mod_three_structure hn h3 hbal).2.2
        rw [hpf] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega
      -- Bound p1 ∈ {5, 7}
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
      · -- Case p1 = 5: bound p2 ≤ 29
        have hp2_le29 : p2 ≤ 29 := by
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
        · -- (3, 5, 7, p3): 105 | n => v_3 = 1 => p3 < 36
          have h105 : 105 ∣ n :=
            (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2
          have hv3 := excess_two_105_forces_v3_eq_one hn hbal h105
          have hp3_lt36 : p3 < 36 := by
            by_contra! hge36
            have hsig : sigma 1 n = 4 * sigma 1 (5 ^ n.factorization 5) *
                sigma 1 (7 ^ n.factorization 7) * sigma 1 (p3 ^ n.factorization p3) := by
              rw [sigma_prime_factor_product hn0, hpf,
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton, hv3, pow_one, show sigma 1 3 = 4 by decide]
              ring
            have hfac : n = 3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 * p3 ^ n.factorization p3 := by
              have := Nat.prod_factorization_pow_eq_self hn0
              simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
              rw [Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton, hv3, pow_one] at this
              linarith [show 3 * (5 ^ n.factorization 5 * (7 ^ n.factorization 7 * p3 ^ n.factorization p3)) =
                3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 * p3 ^ n.factorization p3 by ring]
            have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) (n.factorization 5)
            have h7lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 7) (n.factorization 7)
            have hp3lt := sigma_prime_pow_mul_pred_lt hp3 (n.factorization p3)
            have hmul : sigma 1 n * (4 * 6 * (p3 - 1)) ≤
                4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) * (p3 ^ n.factorization p3 * p3) := by
              rw [hsig]
              have h1 := Nat.mul_le_mul h5lt.le h7lt.le
              have h2 := Nat.mul_le_mul h1 hp3lt.le
              have h3' := Nat.mul_le_mul_left 4 h2
              linarith [show 4 * sigma 1 (5 ^ n.factorization 5) * sigma 1 (7 ^ n.factorization 7) *
                  sigma 1 (p3 ^ n.factorization p3) * (4 * 6 * (p3 - 1)) =
                  4 * ((sigma 1 (5 ^ n.factorization 5) * 4 * (sigma 1 (7 ^ n.factorization 7) * 6)) *
                  (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1))) by ring,
                show 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) * (p3 ^ n.factorization p3 * p3) =
                  4 * ((5 ^ n.factorization 5 * 5 * (7 ^ n.factorization 7 * 7)) *
                  (p3 ^ n.factorization p3 * p3)) by ring]
            have hprod_n : 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) *
                (p3 ^ n.factorization p3 * p3) * 3 = 140 * n * p3 := by
              calc 4 * (5 ^ n.factorization 5 * 5) * (7 ^ n.factorization 7 * 7) *
                    (p3 ^ n.factorization p3 * p3) * 3
                  = 140 * (3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 * p3 ^ n.factorization p3) * p3 := by ring
                _ = 140 * n * p3 := by rw [← hfac]
            have hlt_n : 2 * n * (4 * 6 * (p3 - 1)) * 3 < 140 * n * p3 := by
              have hpos : 0 < 4 * 6 * (p3 - 1) := by have := hp3.two_le; omega
              have : 2 * n * (4 * 6 * (p3 - 1)) < sigma 1 n * (4 * 6 * (p3 - 1)) :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpos
              omega
            have : n * (144 * (p3 - 1)) < n * (140 * p3) := by linarith
            have := Nat.lt_of_mul_lt_mul_left this
            omega
          have hp3_ge11 : 11 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.1 rfl
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge11 hp3_lt36 (fun h => by simp at h) (fun _ => hv3) cert_3_5_7
        · -- (3, 5, 11, p3): 165 | n => v_3 <= 2 => (13/9)*(5/4)*(11/10)*(p3/(p3-1)) > 2 => p3 < 144
          have h165 : 165 ∣ n :=
            (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 hd1) hd2
          have hv3le := excess_two_165_forces_v3_le_two hn hbal h165
          have hp3_lt144 : p3 < 144 := by
            by_contra! hge144
            have hsig3_le : sigma 1 (3 ^ n.factorization 3) * 9 ≤ 3 ^ n.factorization 3 * 13 := by
              have hv3pos : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
              have hcases : n.factorization 3 = 1 ∨ n.factorization 3 = 2 := by omega
              rcases hcases with h | h <;> rw [h] <;> decide
            have hsig : sigma 1 n = sigma 1 (3 ^ n.factorization 3) * sigma 1 (5 ^ n.factorization 5) *
                sigma 1 (11 ^ n.factorization 11) * sigma 1 (p3 ^ n.factorization p3) := by
              rw [sigma_prime_factor_product hn0, hpf,
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton]
              ring
            have hfac : n = 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
                11 ^ n.factorization 11 * p3 ^ n.factorization p3 := by
              have := Nat.prod_factorization_pow_eq_self hn0
              simp only [Finsupp.prod, Nat.support_factorization, hpf] at this
              rw [Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_insert (by simp; omega),
                  Finset.prod_singleton] at this
              linarith [show 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (11 ^ n.factorization 11 * p3 ^ n.factorization p3)) =
                3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 11 ^ n.factorization 11 * p3 ^ n.factorization p3 by ring]
            have h5lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 5) (n.factorization 5)
            have h11lt := sigma_prime_pow_mul_pred_lt (by decide : Nat.Prime 11) (n.factorization 11)
            have hp3lt := sigma_prime_pow_mul_pred_lt hp3 (n.factorization p3)
            have hmul : sigma 1 n * (9 * 4 * 10 * (p3 - 1)) ≤ n * (13 * 5 * 11 * p3) := by
              have h01' := Nat.mul_le_mul hsig3_le h5lt.le
              have h23' := Nat.mul_le_mul h11lt.le hp3lt.le
              have hall := Nat.mul_le_mul h01' h23'
              calc sigma 1 n * (9 * 4 * 10 * (p3 - 1))
                  = (sigma 1 (3 ^ n.factorization 3) * 9 * (sigma 1 (5 ^ n.factorization 5) * 4)) *
                    (sigma 1 (11 ^ n.factorization 11) * 10 * (sigma 1 (p3 ^ n.factorization p3) * (p3 - 1))) := by
                    rw [hsig]; ring
                _ ≤ (3 ^ n.factorization 3 * 13 * (5 ^ n.factorization 5 * 5)) *
                    (11 ^ n.factorization 11 * 11 * (p3 ^ n.factorization p3 * p3)) := hall
                _ = (3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
                     11 ^ n.factorization 11 * p3 ^ n.factorization p3) * (13 * 5 * 11 * p3) := by ring
                _ = n * (13 * 5 * 11 * p3) := by rw [← hfac]
            have hlt_n : 2 * n * (9 * 4 * 10 * (p3 - 1)) < n * (13 * 5 * 11 * p3) := by
              have hpos : 0 < 9 * 4 * 10 * (p3 - 1) := by have := hp3.two_le; omega
              have : 2 * n * (9 * 4 * 10 * (p3 - 1)) < sigma 1 n * (9 * 4 * 10 * (p3 - 1)) :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpos
              omega
            have : n * (720 * (p3 - 1)) < n * (715 * p3) := by linarith
            have := Nat.lt_of_mul_lt_mul_left this
            omega
          have hp3_ge13 : 13 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.1 rfl
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge13 hp3_lt144 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_3_5_11
        · -- (3, 5, 13, p3): algebraic elimination for all p3 > 13!
          exact elim_3_5_13 hn h3 hbal hp3 h23 hpf
        · -- (3, 5, 17, p3): p3 < 256 and p3 % 3 = 1
          have hp3_lt256 : p3 < 256 := by simp at heuler; omega
          have hp3_ge19 : 19 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.2.2.1 rfl
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge19 hp3_lt256 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_3_5_17
        · -- (3, 5, 19, p3): p3 < 96
          have hp3_lt96 : p3 < 96 := by simp at heuler; omega
          have hp3_ge23 : 23 ≤ p3 := by
            have h3o := Nat.odd_iff.mp ho3
            have hne21 : p3 ≠ 21 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 21) hp3
            omega
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge23 hp3_lt96 (fun h => by simp at h) (fun h => by simp at h) cert_3_5_19
        · -- (3, 5, 23, p3): p3 < 51 and p3 % 3 = 1
          have hp3_lt51 : p3 < 51 := by simp at heuler; omega
          have hp3_ge29 : 29 ≤ p3 := by
            have h3o := Nat.odd_iff.mp ho3
            have hne25 : p3 ≠ 25 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 25) hp3
            have hne27 : p3 ≠ 27 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 27) hp3
            omega
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge29 hp3_lt51 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_3_5_23
        · -- (3, 5, 29, p3): p3 < 35 and p3 % 3 = 1
          have hp3_lt35 : p3 < 35 := by simp at heuler; omega
          have hp3_ge31 : 31 ≤ p3 := by have := Nat.odd_iff.mp ho3; omega
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge31 hp3_lt35 (fun _ => hforce_p3 (by decide) (by decide)) (fun h => by simp at h) cert_3_5_29
      · -- Case p1 = 7: p2 ∈ {11, 13}
        have hp2_cases : p2 = 11 ∨ p2 = 13 := by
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
        · -- (3, 7, 11, p3): p3 < 27
          have hp3_lt27 : p3 < 27 := by simp at heuler; omega
          have hp3_ge13 : 13 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.1 rfl
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge13 hp3_lt27 (fun h => by simp at h) (fun h => by simp at h) cert_3_7_11
        · -- (3, 7, 13, p3): p3 < 20
          have hp3_lt20 : p3 < 20 := by simp at heuler; omega
          have hp3_ge17 : 17 ≤ p3 := (prime_ge_next hp3 ho3 h23).2.2.2.1 rfl
          exact checkRange_elim hn h3 hbal (by decide) (by decide) hp3 h01 h12 h23 hpf
            hp3_ge17 hp3_lt20 (fun h => by simp at h) (fun h => by simp at h) cert_3_7_13
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen4; try omega
  · have := excess_two_not_three_omega_ge_seven hn h3 hab; omega

/- ### Part 8: Largest-prime-power cofactor reduction (`H1`, `H2`, `cofactor_criterion`, `main`) -/

/-- Geometric-series cofactor reconstruction: any odd cofactor `b` and coprime odd prime power `p^e`
satisfying the cleared-denominator balance equation produce an odd excess-2 number `b * p^e`. -/
def H1 : Prop :=
  ∀ b p e : ℕ, Odd b → p.Prime → Odd p → b.Coprime p → 1 ≤ e →
    sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + 2) * (p - 1) →
    Odd (b * p ^ e) ∧ sigma 1 (b * p ^ e) = 2 * (b * p ^ e) + 2

/-- Largest-prime-power cofactor target for odd excess-2 numbers: find an odd deficient cofactor `b`
with `4 ≤ b.primeFactors.card` (`6 ≤ b.primeFactors.card` if `¬ 3 ∣ b`), coprime to `σ(b)`, obeying
the mod-3 and `105/165/195` exponent laws, and a strictly larger odd prime power `p^e` bounded by
`(2*b - σ(b)) * p < 2*b`, dividing `σ(b) + 2*(p - 1)`, and solving the cleared-denominator balance. -/
def H2 : Prop :=
  ∃ b p e : ℕ,
    Odd b ∧ p.Prime ∧ Odd p ∧ b.Coprime p ∧ 1 ≤ e ∧
    (∀ q ∈ b.primeFactors, q < p) ∧
    4 ≤ b.primeFactors.card ∧
    (¬ 3 ∣ b → 6 ≤ b.primeFactors.card) ∧
    sigma 1 b < 2 * b ∧
    (2 * b - sigma 1 b) * p < 2 * b ∧
    b.Coprime (sigma 1 b) ∧
    p ^ e ∣ sigma 1 b + 2 * (p - 1) ∧
    (3 ∣ b →
      (p % 3 = 2 → Even e) ∧
      (p % 3 = 1 → e % 3 ≠ 2) ∧
      (∀ q ∈ b.primeFactors, q % 3 = 2 → Even (b.factorization q)) ∧
      (∀ q ∈ b.primeFactors, q % 3 = 1 → b.factorization q % 3 ≠ 2) ∧
      (105 ∣ b → b.factorization 3 = 1) ∧
      (165 ∣ b → b.factorization 3 ≤ 2) ∧
      (195 ∣ b → b.factorization 3 = 1 ∨
        (b.factorization 3 = 4 ∧ b.factorization 5 = 2 ∧ b.factorization 13 = 1))) ∧
    sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + 2) * (p - 1)

/-- The cofactor reduction is lossless: `H2` is equivalent to the parent excess-2 target. -/
theorem cofactor_criterion :
    H2 ↔ OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H2 := by
  rw [OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.excess_two_criterion]
  constructor
  · rintro ⟨b, p, e, hbo, hp, hpo, hcop, _, _, _, _, _, _, _, _, _, hbal_eq⟩
    refine ⟨b * p ^ e, hbo.mul hpo.pow, ?_⟩
    have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
      rw [sigma_one_apply_prime_pow hp]
      simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
    have hsub : sigma 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by omega
    have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
    apply Nat.eq_of_mul_eq_mul_right hpm1
    calc sigma 1 (b * p ^ e) * (p - 1)
        = (sigma 1 b * sigma 1 (p ^ e)) * (p - 1) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
      _ = sigma 1 b * (sigma 1 (p ^ e) * (p - 1)) := by ring
      _ = sigma 1 b * (p ^ (e + 1) - 1) := by rw [hsub]
      _ = (2 * b * p ^ e + 2) * (p - 1) := hbal_eq
      _ = (2 * (b * p ^ e) + 2) * (p - 1) := by ring
  · rintro ⟨n, hn, hbal⟩
    have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
    have h5 : 5 ≤ n.primeFactors.card := excess_two_omega_ge_five hn hbal
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := n.primeFactors.max' hne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hpo : Odd p := odd_divisor hp_dvd hn
    let e := n.factorization p
    have he1 : 1 ≤ e := hp.factorization_pos_of_dvd hn0 hp_dvd
    let b := n / p ^ e
    have hbpe : b * p ^ e = n := by
      rw [mul_comm]
      exact Nat.ordProj_mul_ordCompl_eq_self n p
    have hb_dvd : b ∣ n := ⟨p ^ e, hbpe.symm⟩
    have hbo : Odd b := odd_divisor hb_dvd hn
    have hb0 : b ≠ 0 := by obtain ⟨k, hk⟩ := hbo; omega
    have hcop : b.Coprime p := (Nat.coprime_ordCompl hp hn0).symm
    have hb_pf : b.primeFactors = n.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hq, hqb, _⟩
        refine ⟨?_, hq, hqb.trans hb_dvd, hn0⟩
        rintro rfl
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop.symm hqb
      · rintro ⟨hqne, hq, hqn, _⟩
        refine ⟨hq, ?_, hb0⟩
        have hcop_q : Nat.Coprime q (p ^ e) := ((Nat.coprime_primes hq hp).mpr hqne).pow_right e
        rw [← hbpe] at hqn
        exact hcop_q.dvd_of_dvd_mul_right hqn
    have hq_lt_p : ∀ q ∈ b.primeFactors, q < p := by
      intro q hq
      rw [hb_pf, Finset.mem_erase] at hq
      exact lt_of_le_of_ne (Finset.le_max' _ _ hq.2) hq.1
    have hb_card : 4 ≤ b.primeFactors.card := by
      rw [hb_pf, Finset.card_erase_of_mem hp_mem]; omega
    have hp_ne_three : p ≠ 3 := by
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < b.primeFactors.card by omega)
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqo := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hq) hbo)
      have hq3 : 3 ≤ q := by have := hqp.two_le; omega
      have := hq_lt_p q hq
      omega
    have h3_iff : 3 ∣ b ↔ 3 ∣ n := by
      constructor
      · exact fun h => h.trans hb_dvd
      · intro h3n
        have h3mem : 3 ∈ b.primeFactors := by
          rw [hb_pf, Finset.mem_erase]
          exact ⟨hp_ne_three.symm, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩⟩
        exact Nat.dvd_of_mem_primeFactors h3mem
    have hb_not3 : ¬ 3 ∣ b → 6 ≤ b.primeFactors.card := by
      intro h3b
      have h7 := excess_two_not_three_omega_ge_seven hn (fun h => h3b (h3_iff.mpr h)) (by omega)
      rw [hb_pf, Finset.card_erase_of_mem hp_mem]; omega
    have hb_prop : b ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hb_dvd, ?_⟩
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      nlinarith
    have hb_def : sigma 1 b < 2 * b :=
      OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.proper_divisors_deficient hn hbal b hb_prop
    have hsig_mul : sigma 1 n = sigma 1 b * sigma 1 (p ^ e) := by
      rw [← hbpe, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have hp_ub : (2 * b - sigma 1 b) * p < 2 * b := by
      have hplt := sigma_prime_pow_mul_pred_lt hp e
      have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
      have h1 : 2 * (b * p ^ e) * (p - 1) < sigma 1 n * (p - 1) := by
        rw [hbpe]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpm1
      have hsb_pos : 0 < sigma 1 b := by
        have h1mem : 1 ∈ b.divisors := Nat.one_mem_divisors.mpr hb0
        have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h1mem
        rw [← sigma_one_apply] at this; omega
      have h2 : sigma 1 n * (p - 1) < sigma 1 b * (p ^ e * p) := by
        rw [hsig_mul, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hplt hsb_pos
      have h3 : p ^ e * (2 * b * (p - 1)) < p ^ e * (sigma 1 b * p) := by
        calc p ^ e * (2 * b * (p - 1)) = 2 * (b * p ^ e) * (p - 1) := by ring
          _ < sigma 1 b * (p ^ e * p) := h1.trans h2
          _ = p ^ e * (sigma 1 b * p) := by ring
      have h4 : 2 * b * (p - 1) < sigma 1 b * p := Nat.lt_of_mul_lt_mul_left h3
      have hsub : (2 * b - sigma 1 b) * p + sigma 1 b * p = 2 * b * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hb_def.le]
      have hpm1_eq : 2 * b * (p - 1) + 2 * b = 2 * b * p := by
        have := hp.two_le
        calc 2 * b * (p - 1) + 2 * b = 2 * b * ((p - 1) + 1) := by ring
          _ = 2 * b * p := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hb_cop_sig : b.Coprime (sigma 1 b) :=
      ((gcd_sigma_excess_two hn hbal).coprime_dvd_left hb_dvd).coprime_dvd_right
        ⟨sigma 1 (p ^ e), hsig_mul⟩
    have hpe_dvd : p ^ e ∣ sigma 1 b + 2 * (p - 1) :=
      OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.prime_power_divisibility hp hcop
        (by rw [hbpe]; exact hbal)
    have hfac_eq : ∀ q, q ≠ p → b.factorization q = n.factorization q := by
      intro q hqp
      have hnfac : n.factorization q = b.factorization q + (p ^ e).factorization q := by
        rw [← hbpe, Nat.factorization_mul hb0 (pow_ne_zero e hp.ne_zero), Finsupp.add_apply]
      have hpq : (p ^ e).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_apply,
            if_neg hqp.symm, smul_zero]
      omega
    have hmod3_b : 3 ∣ b →
        (p % 3 = 2 → Even e) ∧
        (p % 3 = 1 → e % 3 ≠ 2) ∧
        (∀ q ∈ b.primeFactors, q % 3 = 2 → Even (b.factorization q)) ∧
        (∀ q ∈ b.primeFactors, q % 3 = 1 → b.factorization q % 3 ≠ 2) ∧
        (105 ∣ b → b.factorization 3 = 1) ∧
        (165 ∣ b → b.factorization 3 ≤ 2) ∧
        (195 ∣ b → b.factorization 3 = 1 ∨
          (b.factorization 3 = 4 ∧ b.factorization 5 = 2 ∧ b.factorization 13 = 1)) := by
      intro h3b
      have h3n : 3 ∣ n := h3_iff.mp h3b
      have hm3 := mod_three_structure hn h3n hbal
      refine ⟨fun hp2 => hm3.1 p hp_mem hp2, fun hp1 => hm3.2.1 p hp_mem hp1, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq hq2
        have hqne : q ≠ p := (hq_lt_p q hq).ne
        have hqn : q ∈ n.primeFactors := by rw [hb_pf] at hq; exact (Finset.mem_erase.mp hq).2
        rw [hfac_eq q hqne]; exact hm3.1 q hqn hq2
      · intro q hq hq1
        have hqne : q ≠ p := (hq_lt_p q hq).ne
        have hqn : q ∈ n.primeFactors := by rw [hb_pf] at hq; exact (Finset.mem_erase.mp hq).2
        rw [hfac_eq q hqne]; exact hm3.2.1 q hqn hq1
      · intro h105
        rw [hfac_eq 3 hp_ne_three.symm]
        exact excess_two_105_forces_v3_eq_one hn hbal (h105.trans hb_dvd)
      · intro h165
        rw [hfac_eq 3 hp_ne_three.symm]
        exact excess_two_165_forces_v3_le_two hn hbal (h165.trans hb_dvd)
      · intro h195
        have h5b : 5 ∈ b.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 5 ∣ 195).trans h195, hb0⟩
        have h13b : 13 ∈ b.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 13 ∣ 195).trans h195, hb0⟩
        rw [hfac_eq 3 hp_ne_three.symm, hfac_eq 5 (hq_lt_p 5 h5b).ne, hfac_eq 13 (hq_lt_p 13 h13b).ne]
        exact excess_two_195_forces_exact_exps hn hbal (h195.trans hb_dvd)
    have hbal_eq : sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + 2) * (p - 1) := by
      have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
        rw [sigma_one_apply_prime_pow hp]
        simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
      have hsub : p ^ (e + 1) - 1 = sigma 1 (p ^ e) * (p - 1) := by omega
      calc sigma 1 b * (p ^ (e + 1) - 1)
          = sigma 1 b * (sigma 1 (p ^ e) * (p - 1)) := by rw [hsub]
        _ = (sigma 1 b * sigma 1 (p ^ e)) * (p - 1) := by ring
        _ = sigma 1 n * (p - 1) := by rw [hsig_mul]
        _ = (2 * n + 2) * (p - 1) := by rw [hbal]
        _ = (2 * b * p ^ e + 2) * (p - 1) := by rw [← hbpe]; ring
    exact ⟨b, p, e, hbo, hp, hpo, hcop, he1, hq_lt_p, hb_card, hb_not3, hb_def, hp_ub,
      hb_cop_sig, hpe_dvd, hmod3_b, hbal_eq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H2 := by
  intro recon hit
  obtain ⟨b, p, e, hbo, hp, hpo, hcop, he1, _, _, _, _, _, _, _, _, hbal_eq⟩ := hit
  exact OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.excess_two_criterion.mpr
    ⟨b * p ^ e, recon b p e hbo hp hpo hcop he1 hbal_eq⟩

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3_H2_R1
