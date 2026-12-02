import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Largest-prime-power cofactor reduction and unconditional prime-factor lower bounds
# for the four coprime-excess targets of Erdos470.erdos_470.parts.i.R2.H2.R2

Credit: @animeinc.

For all four `(M, E)` pairs `(6, 10)`, `(78, 14)`, `(30, 22)`, `(210, 26)` of
`OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2` (`n.Coprime M ∧ σ(n) = 2*n + E`), we prove unconditionally:
1. Every proper divisor of `n` is strictly deficient (`∀ d ∈ n.properDivisors, σ(d) < 2*d`).
2. `Nat.gcd n (σ(n)) ∣ E / 2` (so no prime `q ≠ E / 2` divides both `n` and `σ(n)`), and for every
   exact prime-power factor `p^e || n` (`n = b * p^e`), `p^e ∣ σ(b) + E * (p - 1)` and
   `(2*b - σ(b)) * p < 2*b`.
3. Sharp unconditional prime-factor lower bounds (including conditional upgrades when the smallest
   allowed prime does not divide `n`):
   - `(M = 6,   E = 10)`: `8 ≤ ω(n)` (eliminating all 4 surviving 7-prime supports via kernel-sound
     box subdivision `checkBoxL`), and `¬ 5 ∣ n → 15 ≤ ω(n)`;
   - `(M = 78,  E = 14)`: `9 ≤ ω(n)` (eliminating both surviving 8-prime supports via `checkBoxL`),
     and `¬ 5 ∣ n → 19 ≤ ω(n)`;
   - `(M = 30,  E = 22)`: `15 ≤ ω(n)`, and `¬ 7 ∣ n → 27 ≤ ω(n)`;
   - `(M = 210, E = 26)`: `27 ≤ ω(n)`, and `¬ 11 ∣ n → 41 ≤ ω(n)`.
4. Exact mod-8 odd-exponent structure:
   - for `E ∈ {10, 26}` (`E % 8 = 2`) and `n % 4 = 1`, every odd-exponent prime satisfies `p % 4 = 1`
     and there are at most `2` odd-exponent primes (`1` with `v_p % 8 = 3` or `2` with `v_p % 4 = 1`);
   - for `E ∈ {14, 22}` (`E % 8 = 6`) and `n % 4 = 3`, there is a unique odd-exponent prime `p`,
     satisfying `p % 8 = 3` and `v_p % 4 = 1`.

Splitting `n = b * p^e` at its largest prime factor `p` yields a lossless reduction (`cofactor_criterion`)
of `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2` to `H1` (cofactor reconstruction) and `H2`
(constrained cofactor search).
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Part 1: Basic arithmetic, coprimality, prime-power divisibility, and proper-divisor deficiency -/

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

/-- For any odd `n` with `σ(n) = 2*n + 2*h`, `Nat.gcd n (σ(n))` divides `h`. -/
theorem gcd_sigma_dvd_half_excess {n h : ℕ} (hn : Odd n) (hbal : sigma 1 n = 2 * n + 2 * h) :
    Nat.gcd n (sigma 1 n) ∣ h := by
  have hdvd1 : Nat.gcd n (sigma 1 n) ∣ 2 * h := by
    have h1 : Nat.gcd n (sigma 1 n) ∣ n := Nat.gcd_dvd_left n (sigma 1 n)
    have h2 : Nat.gcd n (sigma 1 n) ∣ sigma 1 n := Nat.gcd_dvd_right n (sigma 1 n)
    have h2' : Nat.gcd n (sigma 1 n) ∣ 2 * n + 2 * h := by
      conv_rhs => rw [← hbal]
      exact h2
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).mp h2'
  have hodd_g : Odd (Nat.gcd n (sigma 1 n)) := odd_divisor (Nat.gcd_dvd_left n (sigma 1 n)) hn
  exact (Nat.coprime_two_right.mpr hodd_g).dvd_of_dvd_mul_left hdvd1

/-- If `Odd n`, `σ(n) = 2*n + E` with `E = 2*h`, and `q ∈ n.primeFactors` satisfies `q ≠ h`
where `h` is prime (or more generally `¬ q ∣ h`), then `q` cannot divide `σ(r^{v_r(n)})`
for any `r ∈ n.primeFactors`. -/
theorem prime_not_dvd_sigma_factor_of_not_dvd_half {n h q r : ℕ} (hn : Odd n)
    (hbal : sigma 1 n = 2 * n + 2 * h) (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hqnd : ¬ q ∣ h) : ¬ (q ∣ sigma 1 (r ^ n.factorization r)) := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  intro hdiv
  have hdiv_sig : q ∣ sigma 1 n := by
    rw [sigma_prime_factor_product hn0]
    exact hdiv.trans (Finset.dvd_prod_of_mem _ hr)
  have hq_gcd : q ∣ Nat.gcd n (sigma 1 n) :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hdiv_sig
  exact hqnd (hq_gcd.trans (gcd_sigma_dvd_half_excess hn hbal))

/-- General prime-power divisibility for any excess `E`: if `b.Coprime p`, `p.Prime`,
and `σ(b * p^e) = 2 * (b * p^e) + E`, then `p^e ∣ σ(b) + E * (p - 1)`. -/
theorem prime_power_divisibility_general {b p e E : ℕ} (hp : p.Prime) (hcop : b.Coprime p)
    (hbal : sigma 1 (b * p ^ e) = 2 * (b * p ^ e) + E) :
    p ^ e ∣ sigma 1 b + E * (p - 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)] at hbal
  have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
  have hid : p ^ e * (sigma 1 b * p) =
      (2 * b * (p - 1)) * p ^ e + (sigma 1 b + E * (p - 1)) := by
    calc
      p ^ e * (sigma 1 b * p) = sigma 1 b * p ^ (e + 1) := by rw [pow_succ]; ring
      _ = sigma 1 b * (sigma 1 (p ^ e) * (p - 1) + 1) := by rw [hgeo]
      _ = (sigma 1 b * sigma 1 (p ^ e)) * (p - 1) + sigma 1 b := by ring
      _ = (2 * (b * p ^ e) + E) * (p - 1) + sigma 1 b := by rw [hbal]
      _ = _ := by ring
  exact (Nat.dvd_add_right (dvd_mul_left (p ^ e) (2 * b * (p - 1)))).mp
    (hid ▸ dvd_mul_right (p ^ e) (sigma 1 b * p))

private def sigmaSmall (b : ℕ) : ℕ :=
  ((List.range (b + 1)).filter (fun d => d != 0 && b % d == 0)).sum

private theorem sigmaSmall_eq (b : ℕ) : sigmaSmall b = sigma 1 b := by
  rw [sigma_one_apply]
  unfold sigmaSmall
  have hset : ((List.range (b + 1)).filter (fun d => d != 0 && b % d == 0)).toFinset = b.divisors := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨hlt, hd0, hmod⟩
      refine ⟨Nat.dvd_of_mod_eq_zero hmod, ?_⟩
      intro hb0; subst hb0; omega
    · rintro ⟨hdvd, hb0⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hb0)
      have hdle : d ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd
      exact ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  have hnd : ((List.range (b + 1)).filter (fun d => d != 0 && b % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← hset, List.sum_toFinset _ hnd]
  simp

private def noProperDivObstruction (M E : ℕ) : Bool :=
  (List.range E).all fun b =>
    if 2 ≤ b && Nat.gcd b M == 1 then
      let sb := sigmaSmall b
      if sb ≤ E then
        let rem := E - sb
        if rem == 0 then false
        else
          (List.range (rem + 1)).all fun p =>
            !(decide (Nat.Prime p) && Nat.gcd p M == 1 && Nat.gcd b p == 1 && rem % p == 0)
      else true
    else true

private theorem cert_no_obs_6_10 : noProperDivObstruction 6 10 = true := by decide +kernel
private theorem cert_no_obs_78_14 : noProperDivObstruction 78 14 = true := by decide +kernel
private theorem cert_no_obs_30_22 : noProperDivObstruction 30 22 = true := by decide +kernel
private theorem cert_no_obs_210_26 : noProperDivObstruction 210 26 = true := by decide +kernel

private theorem abundancyIndex_lt_two_iff {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex < 2 ↔ sigma 1 n < 2 * n := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

private theorem remove_one_prime_cert {M E b p e : ℕ}
    (h6 : 6 ∣ M) (hobs : noProperDivObstruction M E = true)
    (hp : p.Prime) (hcop : b.Coprime p) (hcopM : (b * p ^ (e + 1)).Coprime M)
    (hbal : sigma 1 (b * p ^ (e + 1)) = 2 * (b * p ^ (e + 1)) + E) :
    sigma 1 (b * p ^ e) < 2 * (b * p ^ e) := by
  have hbM : b.Coprime M := hcopM.coprime_dvd_left (dvd_mul_right b _)
  have hpM : p.Coprime M := hcopM.coprime_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) b)
  have hp5 : 5 ≤ p := by
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
        ((hpM.coprime_dvd_right ((by decide : 2 ∣ 6).trans h6)).symm)
      exact this h
    have h3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
        ((hpM.coprime_dvd_right ((by decide : 3 ∣ 6).trans h6)).symm)
      exact this h
    have := hp.two_le
    omega
  have hb_ne0 : b ≠ 0 := by
    intro hb0; subst hb0
    have h1 := hcopM
    simp at h1
    have := Nat.le_of_dvd (by decide : 0 < 1) (h1 ▸ h6)
    omega
  have hb_ge2 : 2 ≤ b := by
    by_contra! hlt
    have hb1 : b = 1 := by omega
    subst hb1
    simp only [one_mul] at hbal
    have hlt_p := sigma_prime_pow_mul_pred_lt hp (e + 1)
    have h1 : 2 * p ^ (e + 1) * (p - 1) ≤ sigma 1 (p ^ (e + 1)) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) (by omega)
    have h2 : 2 * p ^ (e + 1) * (p - 1) < p ^ (e + 1) * p := lt_of_le_of_lt h1 hlt_p
    have hpos : 0 < p ^ (e + 1) := pow_pos hp.pos (e + 1)
    have h3 : p ^ (e + 1) * p < 2 * p ^ (e + 1) * (p - 1) := by
      have : p < 2 * (p - 1) := by omega
      have hmul := Nat.mul_lt_mul_of_pos_left this hpos
      have heq : p ^ (e + 1) * (2 * (p - 1)) = 2 * p ^ (e + 1) * (p - 1) := by ring
      omega
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e + 1)),
      sigma_prime_step p e hp] at hbal
  have hstep : p * sigma 1 (b * p ^ e) + sigma 1 b = 2 * (b * p ^ e) * p + E := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    simpa only [pow_succ, mul_add, mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using hbal
  by_contra! hge
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
  have hjp : p * j + sigma 1 b = E := by
    rw [hj, mul_add] at hstep
    have hex : p * (2 * (b * p ^ e)) = 2 * (b * p ^ e) * p := by ring
    omega
  have hsb_gt_b : b + 1 ≤ sigma 1 b := by
    have hsub : ({1, b} : Finset ℕ) ⊆ b.divisors := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr hb_ne0
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hb_ne0⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
    have hne : (1 : ℕ) ≠ b := by omega
    simp [hne, ← sigma_one_apply] at hle
    omega
  have hb_lt_E : b < E := by omega
  have hall := List.all_eq_true.mp hobs b (List.mem_range.mpr hb_lt_E)
  have hcond1 : (2 ≤ b && Nat.gcd b M == 1) = true := by
    simp [hb_ge2, hbM.gcd_eq_one]
  rw [if_pos hcond1] at hall
  simp only [sigmaSmall_eq] at hall
  have hsb_le : sigma 1 b ≤ E := by omega
  rw [if_pos hsb_le] at hall
  by_cases hrem0 : E - sigma 1 b == 0
  · rw [if_pos hrem0] at hall; simp at hall
  · rw [if_neg hrem0] at hall
    have hjpos : 1 ≤ j := by
      have : E - sigma 1 b ≠ 0 := by simpa using hrem0
      by_contra! hj0
      have : j = 0 := by omega
      subst this; omega
    have hple : p ≤ E - sigma 1 b := by
      have : p * 1 ≤ p * j := Nat.mul_le_mul_left p hjpos
      omega
    have hinner := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
    have hdiv : (E - sigma 1 b) % p = 0 := by
      have : E - sigma 1 b = p * j := by omega
      rw [this]; exact Nat.mul_mod_right p j
    simp [hp, hpM.gcd_eq_one, hcop.gcd_eq_one, hdiv] at hinner

/-- For all four `(M, E)` targets `(6,10), (78,14), (30,22), (210,26)`, every proper divisor
of a solution `n` is strictly deficient (`σ(d) < 2*d`). -/
theorem proper_divisors_deficient_four {n M E : ℕ}
    (hpair : (M = 6 ∧ E = 10) ∨ (M = 78 ∧ E = 14) ∨ (M = 30 ∧ E = 22) ∨ (M = 210 ∧ E = 26))
    (hcopM : n.Coprime M) (hbal : sigma 1 n = 2 * n + E) :
    ∀ d ∈ n.properDivisors, sigma 1 d < 2 * d := by
  have h6obs : 6 ∣ M ∧ noProperDivObstruction M E = true := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, cert_no_obs_6_10⟩
    · exact ⟨by decide, cert_no_obs_78_14⟩
    · exact ⟨by decide, cert_no_obs_30_22⟩
    · exact ⟨by decide, cert_no_obs_210_26⟩
  have hn0 : n ≠ 0 := by
    intro h0; subst h0
    have := hcopM
    simp at this
    have := Nat.le_of_dvd (by decide : 0 < 1) (this ▸ h6obs.1)
    omega
  intro d hd
  obtain ⟨q, hq, hnFactor⟩ := (Nat.mem_properDivisors_iff_exists hn0).mp hd
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hpn : p ∣ n := hpq.trans ⟨d, by rw [hnFactor, mul_comm]⟩
  obtain ⟨e, hexp⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn0 hpn).ne'
  let b := n / p ^ (n.factorization p)
  have hsame : b * p ^ (e + 1) = n := by
    have hexp' : n.factorization p = e + 1 := hexp
    rw [mul_comm, ← hexp']
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : b.Coprime p := (Nat.coprime_ordCompl hp hn0).symm
  have hred := remove_one_prime_cert h6obs.1 h6obs.2 hp hcop (by rwa [hsame]) (by rwa [hsame])
  have hpos : 0 < b * p ^ e := by
    have hrec : (b * p ^ e) * p = n := by rw [mul_assoc, ← pow_succ, hsame]
    by_contra! hz
    have : b * p ^ e = 0 := by omega
    rw [this, zero_mul] at hrec
    exact hn0 hrec.symm
  obtain ⟨j, hqj⟩ := hpq
  have hdvd : d ∣ b * p ^ e := by
    refine ⟨j, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    calc p * (b * p ^ e) = n := by rw [mul_left_comm, ← pow_succ', hsame]
      _ = d * q := hnFactor
      _ = p * (d * j) := by rw [hqj]; ring
  exact (abundancyIndex_lt_two_iff (Nat.pos_of_mem_properDivisors hd)).mp
    ((Nat.abundancyIndex_le_of_dvd hpos.ne' hdvd).trans_lt
      ((abundancyIndex_lt_two_iff hpos).mpr hred))

/- ### Part 2: Generic Euler prime-count lower bound for coprime moduli `M` -/

private theorem euler_prod_strict_bound {n : ℕ} (hn0 : n ≠ 0) (hab : 2 * n < sigma 1 n) :
    2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
  have hne : n.primeFactors.Nonempty := by
    by_contra hempty
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hn1 : n = 1 := by
      have := Nat.prod_factorization_pow_eq_self hn0
      simp only [Finsupp.prod, Nat.support_factorization, h0, Finset.prod_empty] at this
      exact this.symm
    subst hn1; simp at hab
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hprod_lt : sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1)) <
      n * (∏ p ∈ n.primeFactors, p) := by
    calc sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1))
        = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) * (p - 1)) := by
            rw [sigma_prime_factor_product hn0, ← Finset.prod_mul_distrib]
      _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) :=
            Finset.prod_lt_prod_of_nonempty
              (fun p hp => by
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hpos : 0 < sigma 1 (p ^ n.factorization p) := by
                  have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
                    (Nat.one_mem_divisors.mpr (pow_ne_zero (n.factorization p) hpp.ne_zero))
                  rw [← sigma_one_apply] at this; omega
                have := hpp.two_le
                exact Nat.mul_pos hpos (by omega))
              (fun p hp => sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) (n.factorization p))
              hne
      _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, p) :=
            Finset.prod_mul_distrib
      _ = n * (∏ p ∈ n.primeFactors, p) := by rw [hfac]
  have hD_pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have h2n : 2 * n * (∏ p ∈ n.primeFactors, (p - 1)) < sigma 1 n * (∏ p ∈ n.primeFactors, (p - 1)) :=
    Nat.mul_lt_mul_of_pos_right hab hD_pos
  have hlt : n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) := by
    calc n * (2 * ∏ p ∈ n.primeFactors, (p - 1))
        = 2 * n * (∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ < n * (∏ p ∈ n.primeFactors, p) := h2n.trans hprod_lt
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem ratio_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private theorem list_prod_ratio_le :
    ∀ {l m : List ℕ}, l.length = m.length →
      (∀ x ∈ l, 2 ≤ x) → (∀ y ∈ m, 2 ≤ y) →
      List.Forall₂ (· ≥ ·) l m →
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

private theorem take_ratio_le (ms : List ℕ) (k : ℕ) :
    (ms.take k).prod * (ms.map (· - 1)).prod ≤ ms.prod * ((ms.take k).map (· - 1)).prod := by
  have hsplit : ms = ms.take k ++ ms.drop k := (List.take_append_drop k ms).symm
  have hdrop : ((ms.drop k).map (· - 1)).prod ≤ (ms.drop k).prod := by
    induction ms.drop k with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.sub_le x 1) ih
  have hmp : ms.prod = (ms.take k).prod * (ms.drop k).prod := by
    conv_lhs => rw [hsplit, List.prod_append]
  have hmm : (ms.map (· - 1)).prod = ((ms.take k).map (· - 1)).prod * ((ms.drop k).map (· - 1)).prod := by
    conv_lhs => rw [hsplit, List.map_append, List.prod_append]
  rw [hmp, hmm]
  calc (ms.take k).prod * (((ms.take k).map (· - 1)).prod * ((ms.drop k).map (· - 1)).prod)
      = ((ms.take k).prod * ((ms.take k).map (· - 1)).prod) * ((ms.drop k).map (· - 1)).prod := by ring
    _ ≤ ((ms.take k).prod * ((ms.take k).map (· - 1)).prod) * (ms.drop k).prod :=
        Nat.mul_le_mul_left _ hdrop
    _ = (ms.take k).prod * (ms.drop k).prod * ((ms.take k).map (· - 1)).prod := by ring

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

private theorem sort_primeFactors_props {n : ℕ} :
    let l := n.primeFactors.sort (· ≤ ·)
    l.length = n.primeFactors.card ∧
    l.Pairwise (· < ·) ∧
    (∀ p ∈ l, p.Prime ∧ p ∣ n) ∧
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
  have hprops : ∀ p ∈ l, p.Prime ∧ p ∣ n := by
    intro p hp
    rw [hmem] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hprod1 : l.prod = ∏ p ∈ n.primeFactors, p := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]; simp
  have hprod2 : (l.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  exact ⟨hlen, hlt, hprops, hprod1, hprod2⟩

private def noAllowedBetween (M lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let x := lo + k
    !(decide (Nat.Prime x) && Nat.gcd x M == 1)

private def isAllowedPrefix (M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest =>
    decide (prev < p) && noAllowedBetween M (prev + 1) p && isAllowedPrefix M p rest

private theorem noAllowedBetween_sound {M lo hi x : ℕ}
    (hcert : noAllowedBetween M lo hi = true) (hlo : lo ≤ x) (hhi : x < hi)
    (hxp : x.Prime) (hxc : x.Coprime M) : False := by
  have h := List.all_eq_true.mp hcert (x - lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hlo] at h
  simp [hxp, hxc.gcd_eq_one] at h

private theorem isAllowedPrefix_sound {M : ℕ} :
    ∀ {prev : ℕ} {ms l : List ℕ},
      isAllowedPrefix M prev ms = true →
      l.Pairwise (· < ·) →
      (∀ x ∈ l, prev < x ∧ x.Prime ∧ x.Coprime M) →
      l.length ≤ ms.length →
      List.Forall₂ (· ≥ ·) l (ms.take l.length)
  | _, _, [], _, _, _, _ => List.Forall₂.nil
  | _, [], _ :: _, _, _, _, hlen => by simp at hlen
  | prev, p :: rest, a :: ls, hcert, hlt, hprops, hlen => by
    simp only [isAllowedPrefix, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨hprev_p, hno⟩, hrest⟩ := hcert
    obtain ⟨hpa, hap, hac⟩ := hprops a (by simp)
    have hp_le_a : p ≤ a := by
      by_contra! hlt_ap
      exact noAllowedBetween_sound hno (by omega) hlt_ap hap hac
    simp only [List.pairwise_cons] at hlt
    have hprops' : ∀ x ∈ ls, p < x ∧ x.Prime ∧ x.Coprime M := by
      intro x hx
      obtain ⟨_, hxp, hxc⟩ := hprops x (by simp [hx])
      exact ⟨lt_of_le_of_lt hp_le_a (hlt.1 x hx), hxp, hxc⟩
    simp only [List.length_cons, List.take_succ_cons, List.forall₂_cons]
    exact ⟨hp_le_a, isAllowedPrefix_sound hrest hlt.2 hprops' (by simpa using hlen)⟩

private theorem euler_omega_lower_bound_of_cert {n M : ℕ} {ms : List ℕ}
    (hn0 : n ≠ 0) (hcopM : n.Coprime M) (hab : 2 * n < sigma 1 n)
    (hpref : isAllowedPrefix M 1 ms = true)
    (hge2 : ms.all (fun x => decide (2 ≤ x)) = true)
    (hprod : ms.prod ≤ 2 * (ms.map (· - 1)).prod) :
    ms.length + 1 ≤ n.primeFactors.card := by
  have heuler := euler_prod_strict_bound hn0 hab
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props (n := n)
  set l := n.primeFactors.sort (· ≤ ·)
  rw [← hprod1, ← hprod2] at heuler
  by_contra! hsmall
  have hle_len : l.length ≤ ms.length := by omega
  have hprops' : ∀ x ∈ l, 1 < x ∧ x.Prime ∧ x.Coprime M := by
    intro x hx
    obtain ⟨hxp, hxd⟩ := hprops x hx
    exact ⟨hxp.one_lt, hxp, hcopM.coprime_dvd_left hxd⟩
  have hf2 := isAllowedPrefix_sound hpref hlt hprops' hle_len
  have htake_len : l.length = (ms.take l.length).length := by simp [hle_len]
  have hm_ge2 : ∀ y ∈ ms, 2 ≤ y := by
    intro y hy; exact of_decide_eq_true (List.all_eq_true.mp hge2 y hy)
  have hratio1 := list_prod_ratio_le htake_len
    (fun x hx => (hprops x hx).1.two_le)
    (fun y hy => hm_ge2 y (List.mem_of_mem_take hy))
    hf2
  have hratio2 := take_ratio_le ms l.length
  have htake_pos : 0 < ((ms.take l.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := hm_ge2 y (List.mem_of_mem_take hy)
    omega
  have hms_pos : 0 < (ms.map (· - 1)).prod := by
    apply List.prod_pos
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := hm_ge2 y hy
    omega
  have hratio : l.prod * (ms.map (· - 1)).prod ≤ ms.prod * (l.map (· - 1)).prod := by
    have h1 := Nat.mul_le_mul_right ((ms.map (· - 1)).prod) hratio1
    have h2 := Nat.mul_le_mul_right ((l.map (· - 1)).prod) hratio2
    have hmul : ((ms.take l.length).map (· - 1)).prod * (l.prod * (ms.map (· - 1)).prod) ≤
        ((ms.take l.length).map (· - 1)).prod * (ms.prod * (l.map (· - 1)).prod) := by
      calc ((ms.take l.length).map (· - 1)).prod * (l.prod * (ms.map (· - 1)).prod)
          = (l.prod * ((ms.take l.length).map (· - 1)).prod) * (ms.map (· - 1)).prod := by ring
        _ ≤ ((ms.take l.length).prod * (l.map (· - 1)).prod) * (ms.map (· - 1)).prod := h1
        _ = ((ms.take l.length).prod * (ms.map (· - 1)).prod) * (l.map (· - 1)).prod := by ring
        _ ≤ (ms.prod * ((ms.take l.length).map (· - 1)).prod) * (l.map (· - 1)).prod := h2
        _ = ((ms.take l.length).map (· - 1)).prod * (ms.prod * (l.map (· - 1)).prod) := by ring
    exact Nat.le_of_mul_le_mul_left hmul htake_pos
  exact ratio_contra heuler hratio hprod hms_pos

private def ms6 : List ℕ := [5, 7, 11, 13, 17, 19]
private def ms30 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
private def ms78 : List ℕ := [5, 7, 11, 17, 19, 23, 29]
private def ms390 : List ℕ := [7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
private def ms210 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def ms2310 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms6 :
    isAllowedPrefix 6 1 ms6 = true ∧ ms6.all (fun x => decide (2 ≤ x)) = true ∧
    ms6.prod ≤ 2 * (ms6.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms30 :
    isAllowedPrefix 30 1 ms30 = true ∧ ms30.all (fun x => decide (2 ≤ x)) = true ∧
    ms30.prod ≤ 2 * (ms30.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms78 :
    isAllowedPrefix 78 1 ms78 = true ∧ ms78.all (fun x => decide (2 ≤ x)) = true ∧
    ms78.prod ≤ 2 * (ms78.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms390 :
    isAllowedPrefix 390 1 ms390 = true ∧ ms390.all (fun x => decide (2 ≤ x)) = true ∧
    ms390.prod ≤ 2 * (ms390.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms210 :
    isAllowedPrefix 210 1 ms210 = true ∧ ms210.all (fun x => decide (2 ≤ x)) = true ∧
    ms210.prod ≤ 2 * (ms210.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ms2310 :
    isAllowedPrefix 2310 1 ms2310 = true ∧ ms2310.all (fun x => decide (2 ≤ x)) = true ∧
    ms2310.prod ≤ 2 * (ms2310.map (· - 1)).prod := by decide +kernel

theorem omega_ge_7_of_coprime_6 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 6) (hab : 2 * n < sigma 1 n) :
    7 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms6.1 cert_ms6.2.1 cert_ms6.2.2

theorem omega_ge_15_of_coprime_30 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 30) (hab : 2 * n < sigma 1 n) :
    15 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms30.1 cert_ms30.2.1 cert_ms30.2.2

theorem omega_ge_8_of_coprime_78 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 78) (hab : 2 * n < sigma 1 n) :
    8 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms78.1 cert_ms78.2.1 cert_ms78.2.2

theorem omega_ge_19_of_coprime_390 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 390) (hab : 2 * n < sigma 1 n) :
    19 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms390.1 cert_ms390.2.1 cert_ms390.2.2

theorem omega_ge_27_of_coprime_210 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 210) (hab : 2 * n < sigma 1 n) :
    27 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms210.1 cert_ms210.2.1 cert_ms210.2.2

theorem omega_ge_41_of_coprime_2310 {n : ℕ} (hn0 : n ≠ 0) (hc : n.Coprime 2310) (hab : 2 * n < sigma 1 n) :
    41 ≤ n.primeFactors.card :=
  euler_omega_lower_bound_of_cert hn0 hc hab cert_ms2310.1 cert_ms2310.2.1 cert_ms2310.2.2

/- ### Part 3: Generic list-based box subdivision upgrading `(6, 10)` to `ω ≥ 8` and `(78, 14)` to `ω ≥ 9` -/

private def prodL : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodL xs

private theorem prodL_eq (l : List ℕ) : prodL l = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [prodL, ih]

private def modifyAt {α : Type} : List α → ℕ → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: modifyAt xs i f

private theorem modifyAt_mem_bounds {α : Type} (P : α → Prop) :
    ∀ (l : List α) (i : ℕ) (f : α → α),
      (∀ x ∈ l, P x) →
      (∀ (hi : i < l.length), P (f l[i])) →
      ∀ y ∈ modifyAt l i f, P y
  | [], _, _, _, _, y, hy => by simp [modifyAt] at hy
  | x :: xs, 0, f, hall, hf, y, hy => by
    simp only [modifyAt, List.mem_cons] at hy
    rcases hy with rfl | hxs
    · exact hf (by simp)
    · exact hall y (by simp [hxs])
  | x :: xs, i + 1, f, hall, hf, y, hy => by
    simp only [modifyAt, List.mem_cons] at hy
    rcases hy with rfl | hxs
    · exact hall y (by simp)
    · exact modifyAt_mem_bounds P xs i f (fun z hz => hall z (by simp [hz]))
        (fun hi => hf (Nat.succ_lt_succ hi)) y hxs

private def fixedBadL (excl : ℕ) (ps : List ℕ) (st : List (ℕ × ℕ × Bool)) : Bool :=
  st.any fun x => !x.2.2 && ps.any fun q => q != excl && geomSum x.1 x.2.1 % q == 0

private def eulerBadL (st : List (ℕ × ℕ × Bool)) : Bool :=
  let num := prodL (st.map fun x => if x.2.2 then x.1 else geomSum x.1 x.2.1)
  let den := prodL (st.map fun x => if x.2.2 then x.1 - 1 else x.1 ^ x.2.1)
  num <= 2 * den

private def floorBadL (E : ℕ) (st : List (ℕ × ℕ × Bool)) : Bool :=
  let m := prodL (st.map fun x => x.1 ^ x.2.1)
  let s := prodL (st.map fun x => geomSum x.1 x.2.1)
  2 * m <= s && s != 2 * m + E

private def pickBestAux : ℕ → List (ℕ × ℕ × Bool) → Option (ℕ × ℕ) → Option ℕ
  | _, [], none => none
  | _, [], some (bi, _) => some bi
  | idx, (p, a, f) :: rest, best =>
    if !f then pickBestAux (idx + 1) rest best
    else
      let v := p ^ (a + 1)
      let best' := match best with
        | none => some (idx, v)
        | some (bi, bv) => if v < bv then some (idx, v) else some (bi, bv)
      pickBestAux (idx + 1) rest best'

private def pickBestL (st : List (ℕ × ℕ × Bool)) : Option ℕ :=
  pickBestAux 0 st none

private def checkBoxL : ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ × Bool) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, E, excl, ps, st =>
    if fixedBadL excl ps st then true
    else if eulerBadL st then true
    else if floorBadL E st then true
    else
      match pickBestL st with
      | none =>
        let m := prodL (st.map fun x => x.1 ^ x.2.1)
        let s := prodL (st.map fun x => geomSum x.1 x.2.1)
        s != 2 * m + E
      | some i =>
        checkBoxL fuel E excl ps (modifyAt st i fun x => (x.1, x.2.1, false)) &&
        checkBoxL fuel E excl ps (modifyAt st i fun x => (x.1, x.2.1 + 1, true))

private theorem pickBestAux_none :
    ∀ {idx : ℕ} {st : List (ℕ × ℕ × Bool)},
      pickBestAux idx st none = none → ∀ x ∈ st, x.2.2 = false
  | _, [], _, _, hx => by simp at hx
  | idx, (p, a, f) :: rest, h, x, hx => by
    cases f with
    | false =>
      simp only [pickBestAux, Bool.not_false, ↓reduceIte] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact pickBestAux_none h x hx'
    | true =>
      exfalso
      have hsome : ∀ (k : ℕ) (xs : List (ℕ × ℕ × Bool)) (b : ℕ × ℕ),
          pickBestAux k xs (some b) ≠ none := by
        intro k xs
        induction xs generalizing k with
        | nil => intro b; simp [pickBestAux]
        | cons y ys ih =>
          intro b
          rcases y with ⟨p', a', f'⟩
          cases f' <;> simp [pickBestAux]
          · exact ih (k + 1) b
          · split_ifs
            · exact ih (k + 1) _
            · exact ih (k + 1) _
      simp only [pickBestAux, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact hsome (idx + 1) rest (idx, p ^ (a + 1)) h

private theorem list_prod_le_of_forall₂ {xs ys : List ℕ}
    (h : List.Forall₂ (· ≤ ·) xs ys) : xs.prod ≤ ys.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.prod_cons]; exact Nat.mul_le_mul hab ih

private theorem list_prod_dvd_of_forall₂ {xs ys : List ℕ}
    (h : List.Forall₂ (· ∣ ·) xs ys) : xs.prod ∣ ys.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.prod_cons]; exact Nat.mul_dvd_mul hab ih

private theorem list_coprime_prod_right {a : ℕ} :
    ∀ {l : List ℕ}, (∀ b ∈ l, a.Coprime b) → a.Coprime l.prod
  | [], _ => Nat.coprime_one_right a
  | b :: bs, h => (h b (by simp)).mul_right (list_coprime_prod_right fun c hc => h c (by simp [hc]))

private theorem list_sigma_prod_of_nodup :
    ∀ {l : List ℕ} {f : ℕ → ℕ},
      l.Nodup → (∀ p ∈ l, p.Prime) →
      sigma 1 (l.map (fun p => p ^ f p)).prod = (l.map (fun p => sigma 1 (p ^ f p))).prod
  | [], _, _, _ => by simp
  | p :: ps, f, hnd, hp => by
    rw [List.nodup_cons] at hnd
    have hpp := hp p (by simp)
    have hcop : Nat.Coprime (p ^ f p) (ps.map (fun q => q ^ f q)).prod := by
      refine list_coprime_prod_right fun q hq => ?_
      simp only [List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      have hne : p ≠ r := fun h => hnd.1 (h ▸ hr)
      exact ((Nat.coprime_primes hpp (hp r (by simp [hr]))).mpr hne).pow _ _
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
        list_sigma_prod_of_nodup hnd.2 (fun q hq => hp q (by simp [hq]))]

private theorem checkBoxL_sound {n M E : ℕ}
    (hpair : (M = 6 ∧ E = 10) ∨ (M = 78 ∧ E = 14) ∨ (M = 30 ∧ E = 22) ∨ (M = 210 ∧ E = 26))
    (hcopM : n.Coprime M) (hbal : sigma 1 n = 2 * n + E)
    {ps : List ℕ} (hnd : ps.Nodup) (hpf : ps.toFinset = n.primeFactors) :
    ∀ fuel (st : List (ℕ × ℕ × Bool)),
      st.map Prod.fst = ps →
      (∀ x ∈ st, if x.2.2 then x.2.1 ≤ n.factorization x.1 else n.factorization x.1 = x.2.1) →
      checkBoxL fuel E (E / 2) ps st = true → False := by
  have h2M : 2 ∣ M := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hn_odd : Odd n := Nat.coprime_two_right.mp (hcopM.coprime_dvd_right h2M)
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hE_half : E = 2 * (E / 2) ∧ (E / 2).Prime := by
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hps_prime : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have : p ∈ n.primeFactors := hpf ▸ List.mem_toFinset.mpr hp
    exact Nat.prime_of_mem_primeFactors this
  have hps_mem : ∀ p ∈ ps, p ∈ n.primeFactors := fun p hp => hpf ▸ List.mem_toFinset.mpr hp
  have hn_prod : (ps.map (fun p => p ^ n.factorization p)).prod = n := by
    rw [← List.prod_toFinset _ hnd, hpf]
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hsig_prod : (ps.map (fun p => sigma 1 (p ^ n.factorization p))).prod = sigma 1 n := by
    rw [← List.prod_toFinset _ hnd, hpf, ← sigma_prime_factor_product hn0]
  have hdef := proper_divisors_deficient_four hpair hcopM hbal
  intro fuel
  induction fuel with
  | zero => intros; simp [checkBoxL] at *
  | succ fuel ih =>
    intro st hmap hbounds hchk
    simp only [checkBoxL] at hchk
    by_cases hfb : fixedBadL (E / 2) ps st = true
    · simp only [fixedBadL, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
        beq_iff_eq] at hfb
      obtain ⟨⟨p, a, f⟩, hmem, hf, q, hq, hqne, hmod⟩ := hfb
      have hbm := hbounds (p, a, f) hmem
      rw [hf] at hbm; simp only [Bool.false_eq_true, ↓reduceIte] at hbm
      have hp_in : p ∈ ps := by rw [← hmap]; exact List.mem_map.mpr ⟨(p, a, f), hmem, rfl⟩
      have hpp := hps_prime p hp_in
      have hqp := hps_prime q hq
      rw [geomSum_eq_sigma hpp, ← hbm] at hmod
      have hqnd : ¬ q ∣ E / 2 := fun hd =>
        hqne (((Nat.dvd_prime hE_half.2).mp hd).resolve_left hqp.ne_one)
      exact prime_not_dvd_sigma_factor_of_not_dvd_half hn_odd (hE_half.1 ▸ hbal)
        (hps_mem q hq) (hps_mem p hp_in) hqnd (Nat.dvd_of_mod_eq_zero hmod)
    rw [if_neg hfb] at hchk
    by_cases heb : eulerBadL st = true
    · simp only [eulerBadL, prodL_eq, decide_eq_true_eq] at heb
      let ds := st.map fun x => if x.2.2 then x.1 - 1 else x.1 ^ x.2.1
      let ns := st.map fun x => if x.2.2 then x.1 else geomSum x.1 x.2.1
      let sigs := st.map fun x => sigma 1 (x.1 ^ n.factorization x.1)
      let pows := st.map fun x => x.1 ^ n.factorization x.1
      have hps_sig : sigs.prod = sigma 1 n := by
        have : sigs = ps.map (fun p => sigma 1 (p ^ n.factorization p)) := by
          rw [← hmap, List.map_map]; rfl
        rw [this, hsig_prod]
      have hps_pow : pows.prod = n := by
        have : pows = ps.map (fun p => p ^ n.factorization p) := by
          rw [← hmap, List.map_map]; rfl
        rw [this, hn_prod]
      have hzip_le : ∀ l : List (ℕ × ℕ × Bool),
          (∀ x ∈ l, x.1.Prime) →
          (∀ x ∈ l, if x.2.2 then x.2.1 ≤ n.factorization x.1 else n.factorization x.1 = x.2.1) →
          (l.map fun x => sigma 1 (x.1 ^ n.factorization x.1)).prod *
            (l.map fun x => if x.2.2 then x.1 - 1 else x.1 ^ x.2.1).prod ≤
          (l.map fun x => x.1 ^ n.factorization x.1).prod *
            (l.map fun x => if x.2.2 then x.1 else geomSum x.1 x.2.1).prod := by
        intro l
        induction l with
        | nil => intros; simp
        | cons x xs ihl =>
          intro hpr hbd
          have hxpr := hpr x (by simp)
          have hxbd := hbd x (by simp)
          have h1 : sigma 1 (x.1 ^ n.factorization x.1) *
              (if x.2.2 then x.1 - 1 else x.1 ^ x.2.1) ≤
              x.1 ^ n.factorization x.1 * (if x.2.2 then x.1 else geomSum x.1 x.2.1) := by
            cases hf : x.2.2
            · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hxbd ⊢
              rw [hxbd, geomSum_eq_sigma hxpr, mul_comm]
            · simp only [↓reduceIte]
              exact (sigma_prime_pow_mul_pred_lt hxpr _).le
          have h2 := ihl (fun y hy => hpr y (by simp [hy])) (fun y hy => hbd y (by simp [hy]))
          simp only [List.map_cons, List.prod_cons]
          calc (sigma 1 (x.1 ^ n.factorization x.1) * (xs.map fun y => sigma 1 (y.1 ^ n.factorization y.1)).prod) *
                ((if x.2.2 then x.1 - 1 else x.1 ^ x.2.1) * (xs.map fun y => if y.2.2 then y.1 - 1 else y.1 ^ y.2.1).prod)
              = (sigma 1 (x.1 ^ n.factorization x.1) * (if x.2.2 then x.1 - 1 else x.1 ^ x.2.1)) *
                ((xs.map fun y => sigma 1 (y.1 ^ n.factorization y.1)).prod *
                  (xs.map fun y => if y.2.2 then y.1 - 1 else y.1 ^ y.2.1).prod) := by ring
            _ ≤ (x.1 ^ n.factorization x.1 * (if x.2.2 then x.1 else geomSum x.1 x.2.1)) *
                ((xs.map fun y => y.1 ^ n.factorization y.1).prod *
                  (xs.map fun y => if y.2.2 then y.1 else geomSum y.1 y.2.1).prod) := Nat.mul_le_mul h1 h2
            _ = (x.1 ^ n.factorization x.1 * (xs.map fun y => y.1 ^ n.factorization y.1).prod) *
                ((if x.2.2 then x.1 else geomSum x.1 x.2.1) *
                  (xs.map fun y => if y.2.2 then y.1 else geomSum y.1 y.2.1).prod) := by ring
      have hst_pr : ∀ x ∈ st, x.1.Prime := fun x hx =>
        hps_prime x.1 (by rw [← hmap]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hmul : sigma 1 n * ds.prod ≤ n * ns.prod := by
        rw [← hps_sig, ← hps_pow]
        exact hzip_le st hst_pr hbounds
      have hd_pos : 0 < ds.prod := by
        apply List.prod_pos
        intro z hz
        simp only [ds, List.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        have hxp := hst_pr x hx
        cases x.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact pow_pos hxp.pos _
        · simp only [↓reduceIte]; have := hxp.two_le; omega
      have hlt : 2 * n * ds.prod < sigma 1 n * ds.prod :=
        Nat.mul_lt_mul_of_pos_right (by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hd_pos
      have hle_rhs : n * ns.prod ≤ 2 * n * ds.prod := by
        calc n * ns.prod ≤ n * (2 * ds.prod) := Nat.mul_le_mul_left n heb
          _ = 2 * n * ds.prod := by ring
      omega
    rw [if_neg heb] at hchk
    by_cases hflb : floorBadL E st = true
    · simp only [floorBadL, prodL_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hflb
      let m := (st.map fun x => x.1 ^ x.2.1).prod
      have hm_dvd : m ∣ n := by
        rw [← hn_prod, ← hmap, List.map_map]
        apply list_prod_dvd_of_forall₂
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun x hx => ?_
        have hbm := hbounds x hx
        have hle : x.2.1 ≤ n.factorization x.1 := by
          cases hf : x.2.2 <;> rw [hf] at hbm <;> simp at hbm <;> omega
        exact pow_dvd_pow x.1 hle
      have hsm : sigma 1 m = (st.map fun x => geomSum x.1 x.2.1).prod := by
        have haux : ∀ l : List (ℕ × ℕ × Bool),
            (l.map Prod.fst).Nodup → (∀ x ∈ l, x.1.Prime) →
            sigma 1 (l.map fun x => x.1 ^ x.2.1).prod = (l.map fun x => geomSum x.1 x.2.1).prod := by
          intro l
          induction l with
          | nil => intros; simp
          | cons x xs ihl =>
            intro hndl hprl
            simp only [List.map_cons, List.nodup_cons] at hndl
            have hxp := hprl x (by simp)
            have hcop : Nat.Coprime (x.1 ^ x.2.1) (xs.map fun y => y.1 ^ y.2.1).prod := by
              refine list_coprime_prod_right fun z hz => ?_
              simp only [List.mem_map] at hz
              obtain ⟨y, hy, rfl⟩ := hz
              have hne : x.1 ≠ y.1 := fun h => hndl.1 (List.mem_map.mpr ⟨y, hy, h.symm⟩)
              exact ((Nat.coprime_primes hxp (hprl y (by simp [hy]))).mpr hne).pow _ _
            simp only [List.map_cons, List.prod_cons]
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ← geomSum_eq_sigma hxp,
                ihl hndl.2 (fun y hy => hprl y (by simp [hy]))]
        exact haux st (hmap.symm ▸ hnd) (fun x hx => hps_prime x.1 (by rw [← hmap]; exact List.mem_map.mpr ⟨x, hx, rfl⟩))
      by_cases hmn : m = n
      · change 2 * m ≤ (st.map fun x => geomSum x.1 x.2.1).prod ∧
          (st.map fun x => geomSum x.1 x.2.1).prod ≠ 2 * m + E at hflb
        rw [hmn] at hsm hflb
        exact hflb.2 (hsm.symm.trans hbal)
      · have hprop : m ∈ n.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨hm_dvd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm_dvd) hmn⟩
        have hlt := hdef m hprop
        rw [hsm] at hlt
        omega
    rw [if_neg hflb] at hchk
    cases hpick : pickBestL st with
    | none =>
      rw [hpick] at hchk
      simp only [prodL_eq, bne_iff_ne] at hchk
      have hall_false := pickBestAux_none hpick
      have hst_eq : ∀ x ∈ st, n.factorization x.1 = x.2.1 := by
        intro x hx
        have hbm := hbounds x hx
        rw [hall_false x hx] at hbm
        simpa using hbm
      have hm_eq : (st.map fun x => x.1 ^ x.2.1).prod = n := by
        rw [← hn_prod, ← hmap, List.map_map]
        congr 1
        refine List.map_congr_left fun x hx => ?_
        simp only [Function.comp_apply, hst_eq x hx]
      have hs_eq : (st.map fun x => geomSum x.1 x.2.1).prod = sigma 1 n := by
        rw [← hsig_prod, ← hmap, List.map_map]
        congr 1
        refine List.map_congr_left fun x hx => ?_
        have hxp := hps_prime x.1 (by rw [← hmap]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [Function.comp_apply, hst_eq x hx, geomSum_eq_sigma hxp]
      rw [hm_eq, hs_eq] at hchk
      exact hchk hbal
    | some i =>
      rw [hpick] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hmod_map : ∀ (g : ℕ × ℕ × Bool → ℕ × ℕ × Bool), (∀ x, (g x).1 = x.1) →
          (modifyAt st i g).map Prod.fst = ps := by
        intro g hg
        rw [← hmap]
        clear hmap hbounds hchk hfb heb hflb hpick
        induction st generalizing i with
        | nil => simp [modifyAt]
        | cons x xs ihxs =>
          cases i with
          | zero => simp [modifyAt, hg]
          | succ j => simp [modifyAt, ihxs]
      by_cases hi : i < st.length
      · let xi := st[i]
        by_cases heq : n.factorization xi.1 = xi.2.1
        · refine ih (modifyAt st i fun x => (x.1, x.2.1, false))
            (hmod_map _ (fun _ => rfl)) ?_ hchk.1
          refine modifyAt_mem_bounds _ st i _ hbounds (fun _ => ?_)
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact heq
        · refine ih (modifyAt st i fun x => (x.1, x.2.1 + 1, true))
            (hmod_map _ (fun _ => rfl)) ?_ hchk.2
          refine modifyAt_mem_bounds _ st i _ hbounds (fun hi' => ?_)
          simp only [↓reduceIte]
          have hbi := hbounds st[i] (List.getElem_mem hi')
          dsimp only [xi] at heq
          cases hf : st[i].2.2 <;> simp [hf] at hbi <;> omega
      · have hnoop : ∀ (l : List (ℕ × ℕ × Bool)) (j : ℕ) (g : ℕ × ℕ × Bool → ℕ × ℕ × Bool),
            l.length ≤ j → modifyAt l j g = l := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons x xs ihxs =>
            intro j g hj
            cases j with
            | zero => simp at hj
            | succ k => simp [modifyAt, ihxs k g (by simpa using hj)]
        rw [hnoop st i _ (by omega)] at hchk
        exact ih st hmap hbounds hchk.1

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem cert_box_6_10 :
    ([23, 29, 31, 37] : List ℕ).all (fun p6 =>
      let ps := [5, 7, 11, 13, 17, 19, p6]
      checkBoxL 26 10 5 ps (ps.map fun p => (p, 1, true))) = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
private theorem cert_box_78_14 :
    ([31, 37] : List ℕ).all (fun p7 =>
      let ps := [5, 7, 11, 17, 19, 23, 29, p7]
      checkBoxL 26 14 7 ps (ps.map fun p => (p, 1, true))) = true := by decide +kernel

/-- Unconditional upgrade for `(M = 6, E = 10)`: every solution has at least `8` distinct prime factors. -/
theorem omega_ge_8_for_6_10 {n : ℕ} (hc : n.Coprime 6) (hbal : sigma 1 n = 2 * n + 10) :
    8 ≤ n.primeFactors.card := by
  have hn_odd : Odd n := Nat.coprime_two_right.mp (hc.coprime_dvd_right (by decide : 2 ∣ 6))
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hab : 2 * n < sigma 1 n := by omega
  have hge7 := omega_ge_7_of_coprime_6 hn0 hc hab
  by_contra! hlt8
  have hcard7 : n.primeFactors.card = 7 := by omega
  have heuler := euler_prod_strict_bound hn0 hab
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props (n := n)
  set l := n.primeFactors.sort (· ≤ ·)
  rw [← hprod1, ← hprod2] at heuler
  have hlen7 : l.length = 7 := by omega
  have hpref7 : isAllowedPrefix 6 1 [5, 7, 11, 13, 17, 19, 23] = true := by decide +kernel
  have hf2 := isAllowedPrefix_sound hpref7 hlt
    (fun x hx => ⟨(hprops x hx).1.one_lt, (hprops x hx).1, hc.coprime_dvd_left (hprops x hx).2⟩)
    (by simp [hlen7])
  match hl : l with
  | [p0, p1, p2, p3, p4, p5, p6] =>
    simp at hf2
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hf2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hlt
    have hp5_19 : p5 = 19 := by
      by_contra hne
      obtain ⟨hp5p, hp5d⟩ := hprops p5 (by simp)
      obtain ⟨hp6p, hp6d⟩ := hprops p6 (by simp)
      have h5c : p5.Coprime 6 := hc.coprime_dvd_left hp5d
      have h6c : p6.Coprime 6 := hc.coprime_dvd_left hp6d
      have h5ge23 : 23 ≤ p5 := by
        by_contra! hlt23
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 6 20 23 = true)
          (by omega) hlt23 hp5p h5c
      have h6ge29 : 29 ≤ p6 := by
        by_contra! hlt29
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 6 24 29 = true)
          (by omega) hlt29 hp6p h6c
      have hle := list_prod_ratio_le (l := [p0, p1, p2, p3, p4, p5, p6])
        (m := [5, 7, 11, 13, 17, 23, 29]) rfl
        (fun x hx => (hprops x hx).1.two_le) (by decide)
        (by simp [h0, h1, h2, h3, h4, h5ge23, h6ge29])
      exact ratio_contra heuler hle (by decide +kernel) (by decide +kernel)
    subst hp5_19
    -- Now 5 ≤ p0 < p1 < p2 < p3 < p4 < 19 forces [p0..p4] = [5, 7, 11, 13, 17]!
    have hno_in : ∀ x ∈ [p0, p1, p2, p3, p4], x < 19 →
        x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 := by
      intro x hx hx19
      have hxmem : x ∈ [p0, p1, p2, p3, p4, 19, p6] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
      have hxp := (hprops x hxmem).1
      have hxc := hc.coprime_dvd_left (hprops x hxmem).2
      have hxge5 : 5 ≤ x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
      have hne : ∀ a ∈ ([6, 8, 9, 10, 12, 14, 15, 16, 18] : List ℕ), x ≠ a := by
        intro a ha heq; subst heq
        have : ¬ (x.Prime ∧ x.Coprime 6) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact this ⟨hxp, hxc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hne
      omega
    have hp4_17 : p4 = 17 := by have := hno_in p4 (by simp) (by omega); omega
    subst hp4_17
    have hp3_13 : p3 = 13 := by have := hno_in p3 (by simp) (by omega); omega
    subst hp3_13
    have hp2_11 : p2 = 11 := by have := hno_in p2 (by simp) (by omega); omega
    subst hp2_11
    have hp1_7 : p1 = 7 := by have := hno_in p1 (by simp) (by omega); omega
    subst hp1_7
    have hp0_5 : p0 = 5 := by have := hno_in p0 (by simp) (by omega); omega
    subst hp0_5
    have hp6_le40 : p6 < 41 := by
      by_contra! hge41
      have hle := list_prod_ratio_le (l := [5, 7, 11, 13, 17, 19, p6])
        (m := [5, 7, 11, 13, 17, 19, 41]) rfl
        (fun x hx => (hprops x hx).1.two_le) (by decide) (by simp [hge41])
      exact ratio_contra heuler hle (by decide +kernel) (by decide +kernel)
    obtain ⟨hp6p, hp6d⟩ := hprops p6 (by simp)
    have h6c : p6.Coprime 6 := hc.coprime_dvd_left hp6d
    have hp6_mem : p6 ∈ ([23, 29, 31, 37] : List ℕ) := by
      have hcert_p6 : (List.range 41).all (fun k =>
          !(decide (23 ≤ k) && decide (Nat.Prime k) && Nat.gcd k 6 == 1) ||
          k == 23 || k == 29 || k == 31 || k == 37) = true := by decide +kernel
      have h := List.all_eq_true.mp hcert_p6 p6 (List.mem_range.mpr hp6_le40)
      simp [h6, hp6p, h6c.gcd_eq_one] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hcert := List.all_eq_true.mp cert_box_6_10 p6 hp6_mem
    have hnd : ([5, 7, 11, 13, 17, 19, p6] : List ℕ).Nodup := by
      rw [← hl]; exact Finset.sort_nodup _ _
    have hpf : ([5, 7, 11, 13, 17, 19, p6] : List ℕ).toFinset = n.primeFactors := by
      rw [← hl]; ext q; simp [l]
    refine checkBoxL_sound (Or.inl ⟨rfl, rfl⟩) hc hbal hnd hpf 26 _
      (by simp) ?_ hcert
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [↓reduceIte]
    have hqm : q ∈ n.primeFactors := hpf ▸ List.mem_toFinset.mpr hq
    exact (Nat.prime_of_mem_primeFactors hqm).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqm)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen7; try omega

/-- Unconditional upgrade for `(M = 78, E = 14)`: every solution has at least `9` distinct prime factors. -/
theorem omega_ge_9_for_78_14 {n : ℕ} (hc : n.Coprime 78) (hbal : sigma 1 n = 2 * n + 14) :
    9 ≤ n.primeFactors.card := by
  have hn_odd : Odd n := Nat.coprime_two_right.mp (hc.coprime_dvd_right (by decide : 2 ∣ 78))
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hab : 2 * n < sigma 1 n := by omega
  have hge8 := omega_ge_8_of_coprime_78 hn0 hc hab
  by_contra! hlt9
  have hcard8 : n.primeFactors.card = 8 := by omega
  have heuler := euler_prod_strict_bound hn0 hab
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props (n := n)
  set l := n.primeFactors.sort (· ≤ ·)
  rw [← hprod1, ← hprod2] at heuler
  have hlen8 : l.length = 8 := by omega
  have hpref8 : isAllowedPrefix 78 1 [5, 7, 11, 17, 19, 23, 29, 31] = true := by decide +kernel
  have hf2 := isAllowedPrefix_sound hpref8 hlt
    (fun x hx => ⟨(hprops x hx).1.one_lt, (hprops x hx).1, hc.coprime_dvd_left (hprops x hx).2⟩)
    (by simp [hlen8])
  match hl : l with
  | [p0, p1, p2, p3, p4, p5, p6, p7] =>
    simp at hf2
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hf2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hlt
    have hp6_29 : p6 = 29 := by
      by_contra hne
      obtain ⟨hp6p, hp6d⟩ := hprops p6 (by simp)
      obtain ⟨hp7p, hp7d⟩ := hprops p7 (by simp)
      have h6c : p6.Coprime 78 := hc.coprime_dvd_left hp6d
      have h7c : p7.Coprime 78 := hc.coprime_dvd_left hp7d
      have h6ge31 : 31 ≤ p6 := by
        by_contra! hlt31
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 78 30 31 = true)
          (by omega) hlt31 hp6p h6c
      have h7ge37 : 37 ≤ p7 := by
        by_contra! hlt37
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 78 32 37 = true)
          (by omega) hlt37 hp7p h7c
      have hle := list_prod_ratio_le (l := [p0, p1, p2, p3, p4, p5, p6, p7])
        (m := [5, 7, 11, 17, 19, 23, 31, 37]) rfl
        (fun x hx => (hprops x hx).1.two_le) (by decide)
        (by simp [h0, h1, h2, h3, h4, h5, h6ge31, h7ge37])
      exact ratio_contra heuler hle (by decide +kernel) (by decide +kernel)
    subst hp6_29
    have hno_in : ∀ x ∈ [p0, p1, p2, p3, p4, p5], x < 29 →
        x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 17 ∨ x = 19 ∨ x = 23 := by
      have hcert29 : (List.range 29).all (fun k =>
          !(decide (5 ≤ k) && decide (Nat.Prime k) && Nat.gcd k 78 == 1) ||
          k == 5 || k == 7 || k == 11 || k == 17 || k == 19 || k == 23) = true := by decide +kernel
      intro x hx hx29
      have hxmem : x ∈ [p0, p1, p2, p3, p4, p5, 29, p7] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hxp := (hprops x hxmem).1
      have hxc := hc.coprime_dvd_left (hprops x hxmem).2
      have hxge5 : 5 ≤ x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have h := List.all_eq_true.mp hcert29 x (List.mem_range.mpr hx29)
      simp [hxge5, hxp, hxc.gcd_eq_one] at h
      omega
    have hp5_23 : p5 = 23 := by have := hno_in p5 (by simp) (by omega); omega
    subst hp5_23
    have hp4_19 : p4 = 19 := by have := hno_in p4 (by simp) (by omega); omega
    subst hp4_19
    have hp3_17 : p3 = 17 := by have := hno_in p3 (by simp) (by omega); omega
    subst hp3_17
    have hp2_11 : p2 = 11 := by have := hno_in p2 (by simp) (by omega); omega
    subst hp2_11
    have hp1_7 : p1 = 7 := by have := hno_in p1 (by simp) (by omega); omega
    subst hp1_7
    have hp0_5 : p0 = 5 := by have := hno_in p0 (by simp) (by omega); omega
    subst hp0_5
    have hp7_le40 : p7 < 41 := by
      by_contra! hge41
      have hle := list_prod_ratio_le (l := [5, 7, 11, 17, 19, 23, 29, p7])
        (m := [5, 7, 11, 17, 19, 23, 29, 41]) rfl
        (fun x hx => (hprops x hx).1.two_le) (by decide) (by simp [hge41])
      exact ratio_contra heuler hle (by decide +kernel) (by decide +kernel)
    obtain ⟨hp7p, hp7d⟩ := hprops p7 (by simp)
    have h7c : p7.Coprime 78 := hc.coprime_dvd_left hp7d
    have hp7_mem : p7 ∈ ([31, 37] : List ℕ) := by
      have hcert_p7 : (List.range 41).all (fun k =>
          !(decide (31 ≤ k) && decide (Nat.Prime k) && Nat.gcd k 78 == 1) ||
          k == 31 || k == 37) = true := by decide +kernel
      have h := List.all_eq_true.mp hcert_p7 p7 (List.mem_range.mpr hp7_le40)
      simp [h7, hp7p, h7c.gcd_eq_one] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hcert := List.all_eq_true.mp cert_box_78_14 p7 hp7_mem
    have hnd : ([5, 7, 11, 17, 19, 23, 29, p7] : List ℕ).Nodup := by
      rw [← hl]; exact Finset.sort_nodup _ _
    have hpf : ([5, 7, 11, 17, 19, 23, 29, p7] : List ℕ).toFinset = n.primeFactors := by
      rw [← hl]; ext q; simp [l]
    refine checkBoxL_sound (Or.inr (Or.inl ⟨rfl, rfl⟩)) hc hbal hnd hpf 26 _
      (by simp) ?_ hcert
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [↓reduceIte]
    have hqm : q ∈ n.primeFactors := hpf ▸ List.mem_toFinset.mpr hq
    exact (Nat.prime_of_mem_primeFactors hqm).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqm)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen8; try omega

/- ### Part 4: Mod-8 odd-exponent structure for `E % 8 = 2` and `E % 8 = 6` -/

private def oddExponentPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Odd (n.factorization p))

private def oddExponentPrimesThree (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))

private theorem prime_power_pair {p e : ℕ} (hp : p.Prime) (he : Odd e) :
    p + 1 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := he
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp [Finset.sum_range_succ, Nat.add_comm]
  | succ k ih =>
    have index : 2 * (k + 1) + 1 + 1 = 2 * k + 1 + 1 + 1 + 1 := by omega
    rw [index, Finset.sum_range_succ, Finset.sum_range_succ]
    have pair : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) = p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [pow_succ]; ring
    rw [add_assoc, pair]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem power_dvd_sigma {n a : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (subset : s ⊆ n.primeFactors) (localDiv : ∀ p ∈ s, a ∣ sigma 1 (p ^ n.factorization p)) :
    a ^ s.card ∣ sigma 1 n := by
  calc
    a ^ s.card = ∏ _p ∈ s, a := (Finset.prod_const _).symm
    _ ∣ ∏ p ∈ s, sigma 1 (p ^ n.factorization p) := Finset.prod_dvd_prod_of_dvd _ _ localDiv
    _ ∣ ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := Finset.prod_dvd_prod_of_subset _ _ _ subset
    _ = sigma 1 n := (sigma_prime_factor_product hn).symm

private theorem power_cast_four {p e : ℕ} (hp : Odd p) :
    (p : ZMod 4) ^ e = if p % 4 = 3 ∧ Odd e then 3 else 1 := by
  have oddP := Nat.odd_iff.mp hp
  have castP : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by simp
  have square : (3 : ZMod 4) ^ 2 = 1 := by decide
  by_cases p3 : p % 4 = 3
  · have pcast : (p : ZMod 4) = 3 := castP.trans (by simp [p3])
    rw [pcast]
    by_cases oe : Odd e
    · rw [if_pos ⟨p3, oe⟩]
      obtain ⟨k, rfl⟩ := oe
      rw [pow_succ, pow_mul, square, one_pow, one_mul]
    · have ep : e = 2 * (e / 2) := by
        have : e % 2 ≠ 1 := fun h => oe (Nat.odd_iff.mpr h)
        omega
      rw [if_neg (fun h => oe h.2), ep, pow_mul, square, one_pow]
  · have one : p % 4 = 1 := by omega
    have pcast : (p : ZMod 4) = 1 := castP.trans (by simp [one])
    simp [pcast, p3]

private theorem factor_cast_four {n : ℕ} (hn : Odd n) :
    (n : ZMod 4) = 3 ^ (oddExponentPrimesThree n).card := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  have fac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have casted := congrArg (fun k : ℕ => (k : ZMod 4)) fac
  push_cast at casted
  rw [← casted]
  have terms (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p : ZMod 4) ^ n.factorization p = if p % 4 = 3 ∧ Odd (n.factorization p) then 3 else 1 :=
    power_cast_four (odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn)
  rw [Finset.prod_congr rfl terms, Finset.prod_ite]
  simp [oddExponentPrimesThree]

private theorem cast_square_eight {p : ℕ} (hp : Odd p) : (p : ZMod 8) ^ 2 = 1 := by
  have oddP := Nat.odd_iff.mp hp
  have cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [show (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) by simp]
  rcases cases with h | h | h | h <;> rw [h] <;> decide

private theorem sigma_power_cast_eight {p : ℕ} (hp : p.Prime) (op : Odd p) (k : ℕ) :
    (sigma 1 (p ^ (2 * k + 1)) : ZMod 8) = ((k + 1 : ℕ) : ZMod 8) * ((p : ZMod 8) + 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  induction k with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ k ih =>
    have index : 2 * (k + 1) + 1 + 1 = 2 * k + 1 + 1 + 1 + 1 := by omega
    rw [index, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    have ev : (p : ZMod 8) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, cast_square_eight op, one_pow]
    rw [show (p : ZMod 8) ^ (2 * k + 1 + 1 + 1) = (p : ZMod 8) ^ (2 * k + 1 + 1) * p from pow_succ _ _, ev]
    ring

private theorem sigma_power_odd {p e : ℕ} (hp : p.Prime) (op : Odd p) (he : e % 2 = 0) :
    Odd (sigma 1 (p ^ e)) := by
  have pOne : (p : ZMod 2) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 2).mpr (by simpa using Nat.odd_iff.mp op)
  have hcast : (sigma 1 (p ^ e) : ZMod 2) = ((e + 1 : ℕ) : ZMod 2) := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]; simp [pOne]
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hcast
  exact Nat.odd_iff.mpr (by omega)

private theorem odd_remaining_product {n : ℕ} (hn : Odd n) (s : Finset ℕ)
    (subset : s ⊆ n.primeFactors) (evens : ∀ p ∈ s, (n.factorization p) % 2 = 0) :
    Odd (∏ p ∈ s, sigma 1 (p ^ n.factorization p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s absent ih =>
    have hp := subset (Finset.mem_insert_self p s)
    have prime := Nat.prime_of_mem_primeFactors hp
    have oddP := odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn
    rw [Finset.prod_insert absent]
    exact (sigma_power_odd prime oddP (evens p (Finset.mem_insert_self p s))).mul
      (ih (fun q hq => subset (Finset.mem_insert_of_mem hq))
        (fun q hq => evens q (Finset.mem_insert_of_mem hq)))

/-- For any odd `n ≡ 3 (mod 4)` with `σ(n) % 8 = 4` (covering `E = 14` and `E = 22`),
there is a unique prime `p` with odd exponent in `n`, and it satisfies `p % 8 = 3` and `v_p(n) % 4 = 1`. -/
theorem mod_eight_residue_three_structure {n : ℕ} (hn : Odd n) (hn3 : n % 4 = 3)
    (hs8 : sigma 1 n % 8 = 4) :
    ∃ p ∈ n.primeFactors, p % 8 = 3 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
  have hn0 : n ≠ 0 := by omega
  have hne3 : (oddExponentPrimesThree n).Nonempty := by
    by_contra hempty
    have h0 : (oddExponentPrimesThree n).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
    have hcastN : (n : ZMod 4) = 3 := (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by simpa using hn3)
    have eq := factor_cast_four hn
    rw [hcastN, h0, pow_zero] at eq
    exact (by decide : (3 : ZMod 4) ≠ 1) eq
  obtain ⟨p, hp3m⟩ := hne3
  obtain ⟨hpm, hp4, hpodd⟩ := Finset.mem_filter.mp hp3m
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hpo := odd_divisor (Nat.dvd_of_mem_primeFactors hpm) hn
  have h4p : 4 ∣ sigma 1 (p ^ n.factorization p) :=
    (Nat.dvd_iff_mod_eq_zero.mpr (show (p + 1) % 4 = 0 by omega)).trans (prime_power_pair hpp hpodd)
  have hother_even : ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
    intro q hqm hqne
    by_contra hnot
    have hqodd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hnot
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hqo := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hqm) hn)
    have h2q : 2 ∣ sigma 1 (q ^ n.factorization q) :=
      (Nat.dvd_iff_mod_eq_zero.mpr (show (q + 1) % 2 = 0 by omega)).trans (prime_power_pair hqp hqodd)
    have h8 : 8 ∣ ∏ a ∈ ({p, q} : Finset ℕ), sigma 1 (a ^ n.factorization a) := by
      simpa [hqne.symm] using Nat.mul_dvd_mul h4p h2q
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hdiv := h8.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [← sigma_prime_factor_product hn0] at hdiv
    exact (by omega : ¬ sigma 1 n % 8 = 0) (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  let s := n.primeFactors.erase p
  let Q := ∏ a ∈ s, sigma 1 (a ^ n.factorization a)
  have hoddQ : Odd Q := odd_remaining_product hn s (Finset.erase_subset _ _) fun a ha => by
    obtain ⟨hne, ham⟩ := Finset.mem_erase.mp ha
    exact Nat.even_iff.mp (hother_even a ham hne)
  have hprod : Q * sigma 1 (p ^ n.factorization p) = sigma 1 n := by
    rw [sigma_prime_factor_product hn0]
    exact Finset.prod_erase_mul _ _ hpm
  have hcast4 : (sigma 1 n : ZMod 8) = 4 :=
    (ZMod.natCast_eq_natCast_iff' _ 4 8).mpr (by simpa using hs8)
  have hfourQ : 4 * (Q : ZMod 8) = 4 := by
    have hQo := Nat.odd_iff.mp hoddQ
    have hcases : Q % 8 = 1 ∨ Q % 8 = 3 ∨ Q % 8 = 5 ∨ Q % 8 = 7 := by omega
    rw [show (Q : ZMod 8) = ((Q % 8 : ℕ) : ZMod 8) by simp]
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hmult : (sigma 1 (p ^ n.factorization p) : ZMod 8) * (Q : ZMod 8) = 4 := by
    have hcp := congrArg (fun k : ℕ => (k : ZMod 8)) hprod
    push_cast at hcp; rw [mul_comm, hcp, hcast4]
  have hpeq : (sigma 1 (p ^ n.factorization p) : ZMod 8) = 4 := by
    calc (sigma 1 (p ^ n.factorization p) : ZMod 8)
        = (sigma 1 (p ^ n.factorization p) : ZMod 8) * (Q : ZMod 8) * (Q : ZMod 8) := by
          rw [mul_assoc, ← pow_two, cast_square_eight hoddQ, mul_one]
      _ = 4 := by rw [hmult, hfourQ]
  obtain ⟨k, hk⟩ := hpodd
  rw [hk, sigma_power_cast_eight hpp hpo k] at hpeq
  have hchecked : ∀ i j : Fin 8, j.val % 4 = 3 →
      ((i.val + 1 : ℕ) : ZMod 8) * ((j.val : ZMod 8) + 1) = 4 →
      j.val % 8 = 3 ∧ (2 * i.val + 1) % 4 = 1 := by decide +kernel
  let i : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨p % 8, Nat.mod_lt _ (by decide)⟩
  have hcastEq : ((i.val + 1 : ℕ) : ZMod 8) * ((j.val : ZMod 8) + 1) = 4 := by
    simpa [i, j, Nat.cast_add] using hpeq
  have hres := hchecked i j (by dsimp [j]; omega) hcastEq
  dsimp [i, j] at hres
  exact ⟨p, hpm, by omega, by omega, hother_even⟩

/- ### Part 5: Largest-prime-power cofactor reduction (`H1`, `H2`, `cofactor_criterion`, `main`) -/

/-- Geometric-series cofactor reconstruction for the four coprime-excess targets: any cofactor `b`
and coprime prime power `p^e` (`1 ≤ e`) both coprime to `M`, solving the cleared-denominator
balance equation, produce a witness `b * p^e` for `(M, E)`. -/
def H1 : Prop :=
  ∀ M E b p e : ℕ, b.Coprime M → p.Prime → p.Coprime M → b.Coprime p → 1 ≤ e →
    sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + E) * (p - 1) →
    (b * p ^ e).Coprime M ∧ (∑ d ∈ (b * p ^ e).divisors, d) = 2 * (b * p ^ e) + E

/-- Largest-prime-power cofactor target for the four coprime-excess pairs `(6,10), (78,14), (30,22), (210,26)`:
find a strictly deficient cofactor `b` and a strictly larger prime power `p^e`, both coprime to `M`,
satisfying the unconditional prime-count lower bounds (`ω(b) ≥ 7, 8, 14, 26` and conditional
`14, 18, 26, 40`), `(2*b - σ(b)) * p < 2*b`, `Nat.gcd b (σ(b)) ∣ E / 2`, `p^e ∣ σ(b) + E * (p - 1)`,
and the cleared-denominator balance equation. -/
def H2 : Prop :=
  ∃ M E b p e : ℕ,
    ((M = 6 ∧ E = 10) ∨ (M = 78 ∧ E = 14) ∨ (M = 30 ∧ E = 22) ∨ (M = 210 ∧ E = 26)) ∧
    b.Coprime M ∧ p.Prime ∧ p.Coprime M ∧ b.Coprime p ∧ 1 ≤ e ∧
    (∀ q ∈ b.primeFactors, q < p) ∧
    sigma 1 b < 2 * b ∧
    (2 * b - sigma 1 b) * p < 2 * b ∧
    Nat.gcd b (sigma 1 b) ∣ E / 2 ∧
    p ^ e ∣ sigma 1 b + E * (p - 1) ∧
    (M = 6 → 7 ≤ b.primeFactors.card ∧ (¬ 5 ∣ b → 14 ≤ b.primeFactors.card)) ∧
    (M = 78 → 8 ≤ b.primeFactors.card ∧ (¬ 5 ∣ b → 18 ≤ b.primeFactors.card)) ∧
    (M = 30 → 14 ≤ b.primeFactors.card ∧ (¬ 7 ∣ b → 26 ≤ b.primeFactors.card)) ∧
    (M = 210 → 26 ≤ b.primeFactors.card ∧ (¬ 11 ∣ b → 40 ≤ b.primeFactors.card)) ∧
    sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + E) * (p - 1)

/-- The cofactor reduction is lossless: `H2` is equivalent to `OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2`. -/
theorem cofactor_criterion :
    H2 ↔ OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2 := by
  constructor
  · rintro ⟨M, E, b, p, e, hpair, hbM, hp, hpM, hcop, _, _, _, _, _, _, _, _, _, _, hbal_eq⟩
    refine ⟨b * p ^ e, M, E, hpair, hbM.mul_left (hpM.pow_left e), ?_⟩
    rw [← sigma_one_apply]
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
      _ = (2 * b * p ^ e + E) * (p - 1) := hbal_eq
      _ = (2 * (b * p ^ e) + E) * (p - 1) := by ring
  · rintro ⟨n, M, E, hpair, hcopM, hsum⟩
    have hbal : sigma 1 n = 2 * n + E := by rwa [sigma_one_apply]
    have h2E : 2 ∣ M ∧ 0 < E ∧ E = 2 * (E / 2) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hn_odd : Odd n := Nat.coprime_two_right.mp (hcopM.coprime_dvd_right h2E.1)
    have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn_odd; omega
    have hab : 2 * n < sigma 1 n := by omega
    have hcard_ge8 : 8 ≤ n.primeFactors.card := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact omega_ge_8_for_6_10 hcopM hbal
      · have := omega_ge_9_for_78_14 hcopM hbal; omega
      · have := omega_ge_15_of_coprime_30 hn0 hcopM hab; omega
      · have := omega_ge_27_of_coprime_210 hn0 hcopM hab; omega
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := n.primeFactors.max' hne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    let e := n.factorization p
    have he1 : 1 ≤ e := hp.factorization_pos_of_dvd hn0 hp_dvd
    let b := n / p ^ e
    have hbpe : b * p ^ e = n := by
      rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
    have hb_dvd : b ∣ n := ⟨p ^ e, hbpe.symm⟩
    have hbo : Odd b := odd_divisor hb_dvd hn_odd
    have hb0 : b ≠ 0 := by obtain ⟨k, hk⟩ := hbo; omega
    have hcop : b.Coprime p := (Nat.coprime_ordCompl hp hn0).symm
    have hbM : b.Coprime M := hcopM.coprime_dvd_left hb_dvd
    have hpM : p.Coprime M := hcopM.coprime_dvd_left hp_dvd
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
    have hb_card_eq : b.primeFactors.card + 1 = n.primeFactors.card := by
      rw [hb_pf, Finset.card_erase_of_mem hp_mem]
      have := Finset.card_pos.mpr hne; omega
    have hb_prop : b ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hb_dvd, ?_⟩
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      nlinarith
    have hb_def : sigma 1 b < 2 * b :=
      proper_divisors_deficient_four hpair hcopM hbal b hb_prop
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
        rw [hsig_mul, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hplt hsb_pos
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
    have hgcd_b : Nat.gcd b (sigma 1 b) ∣ E / 2 := by
      have hd1 : Nat.gcd b (sigma 1 b) ∣ Nat.gcd n (sigma 1 n) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hb_dvd)
          ((Nat.gcd_dvd_right _ _).trans ⟨sigma 1 (p ^ e), hsig_mul⟩)
      exact hd1.trans (gcd_sigma_dvd_half_excess hn_odd (h2E.2.2 ▸ hbal))
    have hpe_dvd : p ^ e ∣ sigma 1 b + E * (p - 1) :=
      prime_power_divisibility_general hp hcop (by rw [hbpe]; exact hbal)
    -- Helper: if r is the smallest allowed prime for M, then p > r (since b has >= 7 primes coprime to M),
    -- so r | n <-> r | b!
    have hp_gt_of_all_ge : ∀ r : ℕ, (∀ q ∈ b.primeFactors, r ≤ q) → r < p := by
      intro r hr
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < b.primeFactors.card by omega)
      exact lt_of_le_of_lt (hr q hq) (hq_lt_p q hq)
    have h6_bound : M = 6 → 7 ≤ b.primeFactors.card ∧ (¬ 5 ∣ b → 14 ≤ b.primeFactors.card) := by
      intro hM6; subst hM6
      have hE10 : E = 10 := by rcases hpair with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      subst hE10
      have h8 := omega_ge_8_for_6_10 hcopM hbal
      refine ⟨by omega, fun h5b => ?_⟩
      have hp_gt5 : 5 < p := hp_gt_of_all_ge 5 fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqc := hbM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
        by_contra! hlt
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 6 2 5 = true)
          hqp.two_le hlt hqp hqc
      have h5n : ¬ 5 ∣ n := fun h5 => by
        have h5mem : 5 ∈ b.primeFactors := by
          rw [hb_pf, Finset.mem_erase]
          exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩
        exact h5b (Nat.dvd_of_mem_primeFactors h5mem)
      have hc30 : n.Coprime 30 := by
        rw [show (30 : ℕ) = 6 * 5 by decide]
        exact hcopM.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5n).symm
      have := omega_ge_15_of_coprime_30 hn0 hc30 hab; omega
    have h78_bound : M = 78 → 8 ≤ b.primeFactors.card ∧ (¬ 5 ∣ b → 18 ≤ b.primeFactors.card) := by
      intro hM78; subst hM78
      have hE14 : E = 14 := by rcases hpair with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      subst hE14
      have h9 := omega_ge_9_for_78_14 hcopM hbal
      refine ⟨by omega, fun h5b => ?_⟩
      have hp_gt5 : 5 < p := hp_gt_of_all_ge 5 fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqc := hbM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
        by_contra! hlt
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 78 2 5 = true)
          hqp.two_le hlt hqp hqc
      have h5n : ¬ 5 ∣ n := fun h5 => by
        have h5mem : 5 ∈ b.primeFactors := by
          rw [hb_pf, Finset.mem_erase]
          exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩
        exact h5b (Nat.dvd_of_mem_primeFactors h5mem)
      have hc390 : n.Coprime 390 := by
        rw [show (390 : ℕ) = 78 * 5 by decide]
        exact hcopM.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5n).symm
      have := omega_ge_19_of_coprime_390 hn0 hc390 hab; omega
    have h30_bound : M = 30 → 14 ≤ b.primeFactors.card ∧ (¬ 7 ∣ b → 26 ≤ b.primeFactors.card) := by
      intro hM30; subst hM30
      have h15 := omega_ge_15_of_coprime_30 hn0 hcopM hab
      refine ⟨by omega, fun h7b => ?_⟩
      have hp_gt7 : 7 < p := hp_gt_of_all_ge 7 fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqc := hbM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
        by_contra! hlt
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 30 2 7 = true)
          hqp.two_le hlt hqp hqc
      have h7n : ¬ 7 ∣ n := fun h7 => by
        have h7mem : 7 ∈ b.primeFactors := by
          rw [hb_pf, Finset.mem_erase]
          exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h7, hn0⟩⟩
        exact h7b (Nat.dvd_of_mem_primeFactors h7mem)
      have hc210 : n.Coprime 210 := by
        rw [show (210 : ℕ) = 30 * 7 by decide]
        exact hcopM.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7n).symm
      have := omega_ge_27_of_coprime_210 hn0 hc210 hab; omega
    have h210_bound : M = 210 → 26 ≤ b.primeFactors.card ∧ (¬ 11 ∣ b → 40 ≤ b.primeFactors.card) := by
      intro hM210; subst hM210
      have h27 := omega_ge_27_of_coprime_210 hn0 hcopM hab
      refine ⟨by omega, fun h11b => ?_⟩
      have hp_gt11 : 11 < p := hp_gt_of_all_ge 11 fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqc := hbM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
        by_contra! hlt
        exact noAllowedBetween_sound (by decide +kernel : noAllowedBetween 210 2 11 = true)
          hqp.two_le hlt hqp hqc
      have h11n : ¬ 11 ∣ n := fun h11 => by
        have h11mem : 11 ∈ b.primeFactors := by
          rw [hb_pf, Finset.mem_erase]
          exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h11, hn0⟩⟩
        exact h11b (Nat.dvd_of_mem_primeFactors h11mem)
      have hc2310 : n.Coprime 2310 := by
        rw [show (2310 : ℕ) = 210 * 11 by decide]
        exact hcopM.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11n).symm
      have := omega_ge_41_of_coprime_2310 hn0 hc2310 hab; omega
    have hbal_eq : sigma 1 b * (p ^ (e + 1) - 1) = (2 * b * p ^ e + E) * (p - 1) := by
      have hgeo : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
        rw [sigma_one_apply_prime_pow hp]
        simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
      have hsub : p ^ (e + 1) - 1 = sigma 1 (p ^ e) * (p - 1) := by omega
      calc sigma 1 b * (p ^ (e + 1) - 1)
          = sigma 1 b * (sigma 1 (p ^ e) * (p - 1)) := by rw [hsub]
        _ = (sigma 1 b * sigma 1 (p ^ e)) * (p - 1) := by ring
        _ = sigma 1 n * (p - 1) := by rw [hsig_mul]
        _ = (2 * n + E) * (p - 1) := by rw [hbal]
        _ = (2 * b * p ^ e + E) * (p - 1) := by rw [← hbpe]; ring
    exact ⟨M, E, b, p, e, hpair, hbM, hp, hpM, hcop, he1, hq_lt_p, hb_def, hp_ub,
      hgcd_b, hpe_dvd, h6_bound, h78_bound, h30_bound, h210_bound, hbal_eq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2 := by
  intro recon hit
  obtain ⟨M, E, b, p, e, hpair, hbM, hp, hpM, hcop, he1, _, _, _, _, _, _, _, _, _, hbal_eq⟩ := hit
  obtain ⟨hcop_all, hsum⟩ := recon M E b p e hbM hp hpM hcop he1 hbal_eq
  exact ⟨b * p ^ e, M, E, hpair, hcop_all, hsum⟩

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R1
