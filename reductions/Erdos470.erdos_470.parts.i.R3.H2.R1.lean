import OMAReductions.R_Erdos470_erdos_470_parts_i_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Binary-gap odd-prime floor and unconditional omega >= 21 bound for high-abundancy weird numbers

Credit: @animeinc.

For every weird number `n` with abundancy index at least `4` (hypothesis `H2` of
`Erdos470.erdos_470.parts.i.R3`), writing `n = 2^k * m` with `m` odd (`k = n.factorization 2`),
we prove unconditionally:
1. Binary-gap odd-prime floor (`even_weird_odd_prime_gt_two_pow`): every `2^k * p` with `p` an odd
   prime `< 2^(k+1)` is pseudoperfect (via binary subset sums of `{2^0, ..., 2^k}`), and multiples
   of pseudoperfect numbers are pseudoperfect; hence if `1 ≤ k`, every odd prime factor `p` of `n`
   satisfies `2^(k+1) < p`.
2. Sharp unconditional prime-factor lower bounds across all 2-adic valuations `k`:
   - `k = 0` (`Odd n`, `σ(m) ≥ 4*m`): `21 ≤ m.primeFactors.card` (certified against `[3..73]`);
   - `k = 1` (`2 || n`, `3*σ(m) ≥ 8*m`, `P^-(m) ≥ 5`): `20 ≤ m.primeFactors.card` (`[5..73]`);
   - `2 ≤ k` (`4 ∣ n`, `σ(m) > 2*m`, `P^-(m) ≥ 11`): `27 ≤ m.primeFactors.card` (`[11..113]`);
   hence unconditionally `20 ≤ m.primeFactors.card` and `21 ≤ n.primeFactors.card` for every solution!
3. Odd-part extraction (`odd_part_criterion`): `m` is itself an odd weird number satisfying
   `2^(k+2) * m ≤ (2^(k+1) - 1) * σ(m)`, yielding a lossless reduction of
   `OMA.R_Erdos470_erdos_470_parts_i_R3.H2` to `H1` and `H2`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Part 1: Binary subset sums, pseudoperfect multiples, and odd-prime floor -/

private theorem binary_subset_sum :
    ∀ k s : ℕ, s < 2 ^ (k + 1) →
      ∃ T ⊆ (Finset.range (k + 1)).image (fun i => 2 ^ i), ∑ x ∈ T, x = s
  | 0, s, hs => by
    have hcases : s = 0 ∨ s = 1 := by simp at hs; omega
    rcases hcases with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | k + 1, s, hs => by
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    by_cases hlt : s < 2 ^ (k + 1)
    · obtain ⟨T, hTsub, hTsum⟩ := binary_subset_sum k s hlt
      exact ⟨T, hTsub.trans (Finset.image_subset_image (Finset.range_mono (by omega))), hTsum⟩
    · obtain ⟨T, hTsub, hTsum⟩ := binary_subset_sum k (s - 2 ^ (k + 1)) (by omega)
      have hnotmem : 2 ^ (k + 1) ∉ T := by
        intro hmem
        have himg := hTsub hmem
        simp only [Finset.mem_image, Finset.mem_range] at himg
        obtain ⟨i, hi, heq⟩ := himg
        have hlt_pow : 2 ^ i < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) hi
        omega
      refine ⟨insert (2 ^ (k + 1)) T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · exact (Finset.image_subset_image (Finset.range_mono (by omega))) (hTsub hxT)
      · rw [Finset.sum_insert hnotmem, hTsum]
        omega

/-- Every positive multiple of a pseudoperfect number is pseudoperfect. -/
theorem pseudoperfect_mul_of_dvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hpp : d.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨_, S, hSsub, hSsum⟩ := hpp
  obtain ⟨q, rfl⟩ := hd
  have hq : 0 < q := by
    by_contra! hz
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hn; omega
  refine ⟨hn, S.image (· * q), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨had, halt⟩ := Nat.mem_properDivisors.mp (hSsub ha)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right had q, Nat.mul_lt_mul_of_pos_right halt hq⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h), ← Finset.sum_mul, hSsum]

private theorem sum_divisors_two_pow (k : ℕ) :
    sigma 1 (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_one_apply]
  exact OMA.R_Erdos470_erdos_470_parts_i_R3.sum_divisors_two_pow k

/-- For every `k : ℕ` and every odd prime `p < 2^(k+1)`, the number `2^k * p` is pseudoperfect. -/
theorem two_pow_mul_prime_pseudoperfect {k p : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hlt : p < 2 ^ (k + 1)) : (2 ^ k * p).Pseudoperfect := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  have hpos : 0 < 2 ^ k * p := Nat.mul_pos (pow_pos (by decide) k) hp.pos
  have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr hpo).pow_left k
  have hsig2k : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by have := sum_divisors_two_pow k; omega
  have hsig : sigma 1 (2 ^ k * p) = (2 ^ (k + 1) - 1) * (p + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig2k, sigma_one_apply, hp.sum_divisors, add_comm]
  have hpow_ge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hbal : sigma 1 (2 ^ k * p) = 2 * (2 ^ k * p) + (2 ^ (k + 1) - 1 - p) := by
    rw [hsig]
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    zify [hpow_ge1, show p ≤ 2 ^ (k + 1) - 1 by omega]
    ring
  let E := 2 ^ (k + 1) - 1 - p
  obtain ⟨T, hTsub, hTsum⟩ := binary_subset_sum k E (by omega)
  have hTprop : T ⊆ (2 ^ k * p).properDivisors := by
    intro x hx
    have himg := hTsub hx
    simp only [Finset.mem_image, Finset.mem_range] at himg
    obtain ⟨i, hi, rfl⟩ := himg
    have hile : i ≤ k := by omega
    have hpow_le : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hile
    refine Nat.mem_properDivisors.mpr ⟨(pow_dvd_pow 2 hile).trans (dvd_mul_right _ p), ?_⟩
    have : 0 < 2 ^ k := pow_pos (by decide) k
    nlinarith
  refine ⟨hpos, (2 ^ k * p).properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff hTprop (f := fun x => x)
  have hproper := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ k * p)
  rw [← sigma_one_apply] at hproper
  omega

/-- Binary-gap odd-prime floor: for any weird number `n` divisible by `2^k` (`k ≥ 1`),
every odd prime factor `p` of `n` satisfies `2^(k+1) < p`. -/
theorem even_weird_odd_prime_gt_two_pow {n k p : ℕ} (hw : n.Weird) (hk : 1 ≤ k)
    (h2k : 2 ^ k ∣ n) (hp : p.Prime) (hpo : Odd p) (hpn : p ∣ n) : 2 ^ (k + 1) < p := by
  have hn_pos : 0 < n := by
    by_contra! hz
    have hn0 : n = 0 := by omega
    subst hn0; have := hw.1; simp [Nat.Abundant] at this
  by_contra! hle
  have hne : p ≠ 2 ^ (k + 1) := by
    intro heq
    have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
    have := Nat.odd_iff.mp hpo
    omega
  have hlt : p < 2 ^ (k + 1) := lt_of_le_of_ne hle hne
  have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr hpo).pow_left k
  have hdvd : 2 ^ k * p ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2k hpn
  exact hw.2 (pseudoperfect_mul_of_dvd hn_pos hdvd (two_pow_mul_prime_pseudoperfect hp hpo hlt))

/- ### Part 2: General rational Euler prime-count lower bound -/

private theorem sigma_prime_factor_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  have fac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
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

private theorem euler_prod_rational_bound {m A B : ℕ} (hm0 : m ≠ 0) (hB : 0 < B)
    (hAB : B < A) (hab : A * m ≤ B * sigma 1 m) :
    A * (∏ p ∈ m.primeFactors, (p - 1)) < B * (∏ p ∈ m.primeFactors, p) := by
  have hne : m.primeFactors.Nonempty := by
    by_contra hempty
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hm1 : m = 1 := by
      have := Nat.prod_factorization_pow_eq_self hm0
      simp only [Finsupp.prod, Nat.support_factorization, h0, Finset.prod_empty] at this
      exact this.symm
    subst hm1; simp at hab; omega
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  have hprod_lt : sigma 1 m * (∏ p ∈ m.primeFactors, (p - 1)) < m * (∏ p ∈ m.primeFactors, p) := by
    calc sigma 1 m * (∏ p ∈ m.primeFactors, (p - 1))
        = ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) * (p - 1)) := by
            rw [sigma_prime_factor_product hm0, ← Finset.prod_mul_distrib]
      _ < ∏ p ∈ m.primeFactors, (p ^ m.factorization p * p) :=
            Finset.prod_lt_prod_of_nonempty
              (fun p hp => by
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hpos : 0 < sigma 1 (p ^ m.factorization p) := by
                  have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
                    (Nat.one_mem_divisors.mpr (pow_ne_zero (m.factorization p) hpp.ne_zero))
                  rw [← sigma_one_apply] at this; omega
                have := hpp.two_le
                exact Nat.mul_pos hpos (by omega))
              (fun p hp => sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) (m.factorization p))
              hne
      _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) * (∏ p ∈ m.primeFactors, p) :=
            Finset.prod_mul_distrib
      _ = m * (∏ p ∈ m.primeFactors, p) := by rw [hfac]
  have hD_pos : 0 < ∏ p ∈ m.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hstep1 : A * m * (∏ p ∈ m.primeFactors, (p - 1)) ≤ B * sigma 1 m * (∏ p ∈ m.primeFactors, (p - 1)) :=
    Nat.mul_le_mul_right _ hab
  have hstep2 : B * (sigma 1 m * (∏ p ∈ m.primeFactors, (p - 1))) < B * (m * (∏ p ∈ m.primeFactors, p)) :=
    Nat.mul_lt_mul_of_pos_left hprod_lt hB
  have hlt : m * (A * ∏ p ∈ m.primeFactors, (p - 1)) < m * (B * ∏ p ∈ m.primeFactors, p) := by
    calc m * (A * ∏ p ∈ m.primeFactors, (p - 1))
        = A * m * (∏ p ∈ m.primeFactors, (p - 1)) := by ring
      _ ≤ B * (sigma 1 m * (∏ p ∈ m.primeFactors, (p - 1))) := by linarith
      _ < B * (m * (∏ p ∈ m.primeFactors, p)) := hstep2
      _ = m * (B * ∏ p ∈ m.primeFactors, p) := by ring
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
    intro p hp; rw [hmem] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hprod1 : l.prod = ∏ p ∈ n.primeFactors, p := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]; simp
  have hprod2 : (l.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have hto : l.toFinset = n.primeFactors := by ext p; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  exact ⟨hlen, hlt, hprops, hprod1, hprod2⟩

private def noPrimeBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun k => !decide (Nat.Prime (lo + k))

private def isPrimePrefixFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest => decide (prev < p) && noPrimeBetween (prev + 1) p && isPrimePrefixFrom p rest

private theorem noPrimeBetween_sound {lo hi x : ℕ}
    (hcert : noPrimeBetween lo hi = true) (hlo : lo ≤ x) (hhi : x < hi) (hxp : x.Prime) : False := by
  have h := List.all_eq_true.mp hcert (x - lo) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hlo] at h
  simp [hxp] at h

private theorem isPrimePrefixFrom_sound :
    ∀ {prev : ℕ} {ms l : List ℕ},
      isPrimePrefixFrom prev ms = true →
      l.Pairwise (· < ·) →
      (∀ x ∈ l, prev < x ∧ x.Prime) →
      l.length ≤ ms.length →
      List.Forall₂ (· ≥ ·) l (ms.take l.length)
  | _, _, [], _, _, _, _ => List.Forall₂.nil
  | _, [], _ :: _, _, _, _, hlen => by simp at hlen
  | prev, p :: rest, a :: ls, hcert, hlt, hprops, hlen => by
    simp only [isPrimePrefixFrom, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨hprev_p, hno⟩, hrest⟩ := hcert
    obtain ⟨hpa, hap⟩ := hprops a (by simp)
    have hp_le_a : p ≤ a := by
      by_contra! hlt_ap
      exact noPrimeBetween_sound hno (by omega) hlt_ap hap
    simp only [List.pairwise_cons] at hlt
    have hprops' : ∀ x ∈ ls, p < x ∧ x.Prime := by
      intro x hx
      obtain ⟨_, hxp⟩ := hprops x (by simp [hx])
      exact ⟨lt_of_le_of_lt hp_le_a (hlt.1 x hx), hxp⟩
    simp only [List.length_cons, List.take_succ_cons, List.forall₂_cons]
    exact ⟨hp_le_a, isPrimePrefixFrom_sound hrest hlt.2 hprops' (by simpa using hlen)⟩

private theorem euler_omega_lower_bound_rational {m A B minPrev : ℕ} {ms : List ℕ}
    (hm0 : m ≠ 0) (hB : 0 < B) (hAB : B < A) (hab : A * m ≤ B * sigma 1 m)
    (hmin : ∀ p ∈ m.primeFactors, minPrev < p)
    (hpref : isPrimePrefixFrom minPrev ms = true)
    (hge2 : ms.all (fun x => decide (2 ≤ x)) = true)
    (hprod : B * ms.prod ≤ A * (ms.map (· - 1)).prod) :
    ms.length + 1 ≤ m.primeFactors.card := by
  have heuler := euler_prod_rational_bound hm0 hB hAB hab
  obtain ⟨hlen, hlt, hprops, hprod1, hprod2⟩ := sort_primeFactors_props (n := m)
  set l := m.primeFactors.sort (· ≤ ·)
  rw [← hprod1, ← hprod2] at heuler
  by_contra! hsmall
  have hle_len : l.length ≤ ms.length := by omega
  have hprops' : ∀ x ∈ l, minPrev < x ∧ x.Prime := by
    intro x hx
    have hxm : x ∈ m.primeFactors := (Finset.mem_sort _).mp hx
    exact ⟨hmin x hxm, (hprops x hx).1⟩
  have hf2 := isPrimePrefixFrom_sound hpref hlt hprops' hle_len
  have htake_len : l.length = (ms.take l.length).length := by simp [hle_len]
  have hm_ge2 : ∀ y ∈ ms, 2 ≤ y := fun y hy => of_decide_eq_true (List.all_eq_true.mp hge2 y hy)
  have hratio1 := list_prod_ratio_le htake_len
    (fun x hx => (hprops x hx).1.two_le)
    (fun y hy => hm_ge2 y (List.mem_of_mem_take hy))
    hf2
  have hratio2 := take_ratio_le ms l.length
  have htake_pos : 0 < ((ms.take l.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro z hz; simp only [List.mem_map] at hz; obtain ⟨y, hy, rfl⟩ := hz
    have := hm_ge2 y (List.mem_of_mem_take hy); omega
  have hms_pos : 0 < (ms.map (· - 1)).prod := by
    apply List.prod_pos
    intro z hz; simp only [List.mem_map] at hz; obtain ⟨y, hy, rfl⟩ := hz
    have := hm_ge2 y hy; omega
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
  have h1 : A * (l.map (· - 1)).prod * (ms.map (· - 1)).prod < B * l.prod * (ms.map (· - 1)).prod :=
    Nat.mul_lt_mul_of_pos_right heuler hms_pos
  have h2 : B * (l.prod * (ms.map (· - 1)).prod) ≤ B * (ms.prod * (l.map (· - 1)).prod) :=
    Nat.mul_le_mul_left B hratio
  have h3 : (B * ms.prod) * (l.map (· - 1)).prod ≤ (A * (ms.map (· - 1)).prod) * (l.map (· - 1)).prod :=
    Nat.mul_le_mul_right _ hprod
  have hL : B * l.prod * (ms.map (· - 1)).prod = B * (l.prod * (ms.map (· - 1)).prod) := by ring
  have hM : B * (ms.prod * (l.map (· - 1)).prod) = (B * ms.prod) * (l.map (· - 1)).prod := by ring
  have hR : (A * (ms.map (· - 1)).prod) * (l.map (· - 1)).prod =
      A * (l.map (· - 1)).prod * (ms.map (· - 1)).prod := by ring
  omega

private def msOdd4 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def msK1 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def msK2 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_msOdd4 :
    isPrimePrefixFrom 2 msOdd4 = true ∧ msOdd4.all (fun x => decide (2 ≤ x)) = true ∧
    1 * msOdd4.prod ≤ 4 * (msOdd4.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_msK1 :
    isPrimePrefixFrom 4 msK1 = true ∧ msK1.all (fun x => decide (2 ≤ x)) = true ∧
    3 * msK1.prod ≤ 8 * (msK1.map (· - 1)).prod := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert_msK2 :
    isPrimePrefixFrom 8 msK2 = true ∧ msK2.all (fun x => decide (2 ≤ x)) = true ∧
    1 * msK2.prod ≤ 2 * (msK2.map (· - 1)).prod := by decide +kernel

/-- Unconditional structural theorem for every weird number `n` with abundancy index at least `4`:
writing `k = n.factorization 2` and `m = n / 2^k`, `m` is odd and weird, `n` has at least `21`
distinct prime factors (`m` has at least `20`, or `21` if `k = 0`, or `27` if `k ≥ 2`), and
every prime factor of `m` exceeds `2^(k+1)` when `k ≥ 1`. -/
theorem weird_abundancy_ge_four_structure {n : ℕ} (hw : n.Weird)
    (h4 : (4 : ℚ) ≤ Erdos470.AbundancyIndex n) :
    let k := n.factorization 2
    let m := n / 2 ^ k
    Odd m ∧ m.Weird ∧ ¬ (2 ^ k * m).Pseudoperfect ∧
    (1 ≤ k → ∀ p ∈ m.primeFactors, 2 ^ (k + 1) < p) ∧
    20 ≤ m.primeFactors.card ∧ 21 ≤ n.primeFactors.card ∧
    (k = 0 → 21 ≤ m.primeFactors.card) ∧
    (2 ≤ k → 27 ≤ m.primeFactors.card) ∧
    2 ^ (k + 2) * m ≤ (2 ^ (k + 1) - 1) * sigma 1 m := by
  intro k m
  have hn_pos : 0 < n := by
    by_contra! hz
    have hn0 : n = 0 := by omega
    subst hn0; have := hw.1; simp [Nat.Abundant] at this
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h4_nat : 4 * n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    unfold Erdos470.AbundancyIndex at h4
    have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
    have hq : (4 : ℚ) * (n : ℚ) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℚ) := by
      have := (le_div_iff₀ hnq).mp h4; linarith
    exact_mod_cast hq
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hn_eq; exact hn0 hn_eq)
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_ndvd2 : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨r, hr⟩ := h2m
    have hpow1 : 2 ^ (k + 1) ∣ n := ⟨r, by rw [hn_eq, hr]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
    dsimp only [k] at hle; omega
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm_odd).pow_left k
  have hsig_mul : sigma 1 n = (2 ^ (k + 1) - 1) * sigma 1 m := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h2s := sum_divisors_two_pow k
    have : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by omega
    rw [this]
  have hineq : 2 ^ (k + 2) * m ≤ (2 ^ (k + 1) - 1) * sigma 1 m := by
    have h4n : 4 * n = 2 ^ (k + 2) * m := by rw [hn_eq]; ring
    omega
  have hm_ab : 2 * m < sigma 1 m := by
    have hpos_sig : 0 < sigma 1 m := by
      have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hm0)
      rw [← sigma_one_apply] at this; omega
    have hlt1 : (2 ^ (k + 1) - 1) * sigma 1 m < 2 ^ (k + 1) * sigma 1 m :=
      Nat.mul_lt_mul_of_pos_right (by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); omega) hpos_sig
    have hlt2 : 2 ^ (k + 1) * (2 * m) < 2 ^ (k + 1) * sigma 1 m := by
      have : 2 ^ (k + 1) * (2 * m) = 2 ^ (k + 2) * m := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hm_weird : m.Weird := by
    refine ⟨Nat.abundant_iff_sum_divisors.mpr (by rwa [← sigma_one_apply]), fun hpp => ?_⟩
    exact hw.2 (pseudoperfect_mul_of_dvd hn_pos ⟨2 ^ k, by rw [hn_eq, mul_comm]⟩ hpp)
  have hfloor : 1 ≤ k → ∀ p ∈ m.primeFactors, 2 ^ (k + 1) < p := by
    intro hk1 p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact even_weird_odd_prime_gt_two_pow hw hk1 h2k_dvd hpp (Odd.of_dvd_nat hm_odd hpd)
      (hpd.trans ⟨2 ^ k, by rw [hn_eq, mul_comm]⟩)
  have hk0 : k = 0 → 21 ≤ m.primeFactors.card := by
    intro h0
    have h4m : 4 * m ≤ 1 * sigma 1 m := by
      rw [h0] at hineq; simpa using hineq
    have hmin : ∀ p ∈ m.primeFactors, 2 < p := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpo := Nat.odd_iff.mp (Odd.of_dvd_nat hm_odd (Nat.dvd_of_mem_primeFactors hp))
      have := hpp.two_le; omega
    exact euler_omega_lower_bound_rational hm0 (by decide) (by decide) h4m hmin
      cert_msOdd4.1 cert_msOdd4.2.1 cert_msOdd4.2.2
  have hk1 : k = 1 → 20 ≤ m.primeFactors.card := by
    intro h1
    have h8m : 8 * m ≤ 3 * sigma 1 m := by
      rw [h1] at hineq; simpa using hineq
    have hmin : ∀ p ∈ m.primeFactors, 4 < p := fun p hp => by
      have := hfloor (by omega) p hp; rw [h1] at this; simpa using this
    exact euler_omega_lower_bound_rational hm0 (by decide) (by decide) h8m hmin
      cert_msK1.1 cert_msK1.2.1 cert_msK1.2.2
  have hk2 : 2 ≤ k → 27 ≤ m.primeFactors.card := by
    intro h2
    have hmin : ∀ p ∈ m.primeFactors, 8 < p := fun p hp => by
      have hlt := hfloor (by omega) p hp
      have hpow : 8 ≤ 2 ^ (k + 1) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact euler_omega_lower_bound_rational hm0 (by decide) (by decide) (by omega : 2 * m ≤ 1 * sigma 1 m)
      hmin cert_msK2.1 cert_msK2.2.1 cert_msK2.2.2
  have hm_ge20 : 20 ≤ m.primeFactors.card := by
    by_cases h0 : k = 0
    · have := hk0 h0; omega
    · by_cases h1 : k = 1
      · exact hk1 h1
      · have := hk2 (by omega); omega
  have hn_ge21 : 21 ≤ n.primeFactors.card := by
    by_cases h0 : k = 0
    · have hnm : n = m := by rw [hn_eq, h0]; simp
      rw [hnm]; exact hk0 h0
    · have h2m : 2 ∉ m.primeFactors := fun h => hm_ndvd2 (Nat.dvd_of_mem_primeFactors h)
      have hpf : n.primeFactors = insert 2 m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero k (by decide)) hm0,
            Nat.primeFactors_pow 2 h0, Nat.prime_two.primeFactors]
        simp
      rw [hpf, Finset.card_insert_of_notMem h2m]
      omega
  exact ⟨hm_odd, hm_weird, hn_eq ▸ hw.2, hfloor, hm_ge20, hn_ge21, hk0, hk2, hineq⟩

/- ### Part 3: Lossless odd-part reduction (`H1`, `H2`, `odd_part_criterion`, `main`) -/

/-- Sufficient abundancy reconstruction: any odd `m` and `k : ℕ` with `¬ (2^k * m).Pseudoperfect`
and `2^(k+2) * m ≤ (2^(k+1) - 1) * σ(m)` yields a weird number `2^k * m` with abundancy index `≥ 4`. -/
def H1 : Prop :=
  ∀ k m : ℕ, Odd m → ¬ (2 ^ k * m).Pseudoperfect →
    2 ^ (k + 2) * m ≤ (2 ^ (k + 1) - 1) * sigma 1 m →
    (2 ^ k * m).Weird ∧ (4 : ℚ) ≤ Erdos470.AbundancyIndex (2 ^ k * m)

/-- Constrained odd-part target for high-abundancy weird numbers: find `k : ℕ` and an odd weird
number `m` with `¬ (2^k * m).Pseudoperfect`, binary-gap odd-prime floor `1 ≤ k → ∀ p ∈ m.primeFactors,
2^(k+1) < p`, unconditional prime-count lower bounds `20 ≤ ω(m)` (`21` if `k = 0`, `27` if `k ≥ 2`),
and `2^(k+2) * m ≤ (2^(k+1) - 1) * σ(m)`. -/
def H2 : Prop :=
  ∃ k m : ℕ,
    Odd m ∧ m.Weird ∧ ¬ (2 ^ k * m).Pseudoperfect ∧
    (1 ≤ k → ∀ p ∈ m.primeFactors, 2 ^ (k + 1) < p) ∧
    20 ≤ m.primeFactors.card ∧
    (k = 0 → 21 ≤ m.primeFactors.card) ∧
    (2 ≤ k → 27 ≤ m.primeFactors.card) ∧
    2 ^ (k + 2) * m ≤ (2 ^ (k + 1) - 1) * sigma 1 m

/-- The odd-part reduction is lossless: `H2` is equivalent to `OMA.R_Erdos470_erdos_470_parts_i_R3.H2`. -/
theorem odd_part_criterion :
    H2 ↔ OMA.R_Erdos470_erdos_470_parts_i_R3.H2 := by
  constructor
  · rintro ⟨k, m, hm_odd, _, hnp, _, _, _, _, hineq⟩
    have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm_odd; omega
    have hn_pos : 0 < 2 ^ k * m := Nat.mul_pos (pow_pos (by decide) k) hm_pos
    have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm_odd).pow_left k
    have hsig : sigma 1 (2 ^ k * m) = (2 ^ (k + 1) - 1) * sigma 1 m := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
      have := sum_divisors_two_pow k
      rw [show sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 by omega]
    have h4_nat : 4 * (2 ^ k * m) ≤ sigma 1 (2 ^ k * m) := by
      rw [hsig]
      have : 4 * (2 ^ k * m) = 2 ^ (k + 2) * m := by ring
      omega
    refine ⟨2 ^ k * m, ⟨Nat.abundant_iff_sum_divisors.mpr (by rw [← sigma_one_apply]; omega), hnp⟩, ?_⟩
    unfold Erdos470.AbundancyIndex
    have hnq : (0 : ℚ) < ((2 ^ k * m : ℕ) : ℚ) := Nat.cast_pos.mpr hn_pos
    rw [le_div_iff₀ hnq, ← sigma_one_apply]
    exact_mod_cast h4_nat
  · rintro ⟨n, hw, h4⟩
    obtain ⟨hm_odd, hm_weird, hnp, hfl, hm20, _, hk0, hk2, hineq⟩ :=
      weird_abundancy_ge_four_structure hw h4
    exact ⟨n.factorization 2, n / 2 ^ n.factorization 2, hm_odd, hm_weird, hnp, hfl, hm20, hk0, hk2, hineq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R3.H2 := by
  intro recon hit
  obtain ⟨k, m, hm_odd, _, hnp, _, _, _, _, hineq⟩ := hit
  exact ⟨2 ^ k * m, recon k m hm_odd hnp hineq⟩

end OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1
