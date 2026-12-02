import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R1.H1 := by
  intro M E b p e hbM hp hpM hcop _ hbal
  refine ⟨hbM.mul_left (hpM.pow_left e), ?_⟩
  rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
  have hgeo : ArithmeticFunction.sigma 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
    have h1 : ArithmeticFunction.sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)
    omega
  have hmul : ArithmeticFunction.sigma 1 b * ArithmeticFunction.sigma 1 (p ^ e) * (p - 1) =
      (2 * (b * p ^ e) + E) * (p - 1) := by
    calc
      ArithmeticFunction.sigma 1 b * ArithmeticFunction.sigma 1 (p ^ e) * (p - 1)
          = ArithmeticFunction.sigma 1 b * (ArithmeticFunction.sigma 1 (p ^ e) * (p - 1)) := by ring
      _ = ArithmeticFunction.sigma 1 b * (p ^ (e + 1) - 1) := by rw [hgeo]
      _ = (2 * b * p ^ e + E) * (p - 1) := hbal
      _ = (2 * (b * p ^ e) + E) * (p - 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) hmul
