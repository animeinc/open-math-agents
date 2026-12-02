import OMAReductions.R_Erdos470_erdos_470_parts_i_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R1_H1_R1.H1 := by
  intro c p e hc hp hpo hcop he hbal
  have hc_pos : 1 ≤ c := by obtain ⟨k, rfl⟩ := hc; omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hpe_ge : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp_ge2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  refine ⟨by nlinarith, hc.mul hpo.pow, ?_⟩
  rw [← ArithmeticFunction.sigma_one_apply, mul_pow, ← pow_mul, mul_comm e 2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right (2 * e))]
  have hgeo : ArithmeticFunction.sigma 1 (p ^ (2 * e)) * (p - 1) = p ^ (2 * e + 1) - 1 := by
    have h1 : ArithmeticFunction.sigma 1 (p ^ (2 * e)) * (p - 1) + 1 = p ^ (2 * e + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (2 * e + 1)
    omega
  have hmul : ArithmeticFunction.sigma 1 (c ^ 2) * ArithmeticFunction.sigma 1 (p ^ (2 * e)) * (p - 1) =
      (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) := by
    calc
      ArithmeticFunction.sigma 1 (c ^ 2) * ArithmeticFunction.sigma 1 (p ^ (2 * e)) * (p - 1)
          = ArithmeticFunction.sigma 1 (c ^ 2) * (ArithmeticFunction.sigma 1 (p ^ (2 * e)) * (p - 1)) := by ring
      _ = ArithmeticFunction.sigma 1 (c ^ 2) * (p ^ (2 * e + 1) - 1) := by rw [hgeo]
      _ = (2 * (c ^ 2 * p ^ (2 * e)) - 1) * (p - 1) := hbal
  have hsig := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hmul
  have hpos : 1 ≤ 2 * (c ^ 2 * p ^ (2 * e)) := by
    have : 1 ≤ c ^ 2 * p ^ (2 * e) := Nat.mul_pos (by nlinarith) (pow_pos hp.pos _)
    omega
  rw [hsig]; omega
