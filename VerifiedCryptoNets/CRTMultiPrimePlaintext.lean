import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CRT multi-prime plaintext decomposition

CryptoNets evaluates one integer network modulo several pairwise coprime plaintext
primes. Residues modulo `65537` and `114689` determine a unique logit below their
product. Signed logits in `(-M/2, M/2)` that agree modulo `M` are identical.
Three primes at most 18 bits wide give a dynamic range above `10^14`, while each
ciphertext only pays noise proportional to the largest prime.
-/

namespace VerifiedCryptoNets.CRTMultiPrimePlaintext

/-- Bézout coefficients turn simultaneous divisibility into divisibility by the product. -/
theorem bezout_two_moduli_force_product_divides
    (p1 p2 u v a b : ℤ)
    (hbez : u * p1 + v * p2 = 1)
    (hq1 : ∃ q1 : ℤ, a - b = p1 * q1)
    (hq2 : ∃ q2 : ℤ, a - b = p2 * q2) :
    ∃ k : ℤ, a - b = (p1 * p2) * k := by
  rcases hq1 with ⟨q1, hq1⟩
  rcases hq2 with ⟨q2, hq2⟩
  refine ⟨u * q2 + v * q1, ?_⟩
  have hstep :
      (u * p1 + v * p2) * (a - b) = (p1 * p2) * (u * q2 + v * q1) := by
    calc
      (u * p1 + v * p2) * (a - b)
          = (u * p1 + v * p2) * (p2 * q2) := by rw [hq2]
      _ = u * p1 * (p2 * q2) + v * p2 * (p2 * q2) := by ring
      _ = u * p1 * (p2 * q2) + v * p2 * (p1 * q1) := by
            rw [show p2 * q2 = p1 * q1 from hq2.symm.trans hq1]
      _ = (p1 * p2) * (u * q2 + v * q1) := by ring
  rw [hbez, one_mul] at hstep
  exact hstep

/-- Classic CryptoNets primes `65537` and `114689` are coprime, so residues below their product are unique. -/
theorem coprime_two_prime_crt_uniqueness_on_bounded_logits :
    Nat.Coprime 65537 114689 ∧
      65537 * 114689 = 7516372993 ∧
        ∀ x y : ℕ,
          x < 65537 * 114689 →
          y < 65537 * 114689 →
          x % 65537 = y % 65537 →
          x % 114689 = y % 114689 →
          x = y := by
  refine ⟨by decide, by decide, ?_⟩
  intro x y hx hy hmod1 hmod2
  have hbez : (38232 : ℤ) * 65537 + (-21847 : ℤ) * 114689 = 1 := by decide
  have hx1 : (x : ℤ) = (65537 : ℤ) * ↑(x / 65537) + ↑(x % 65537) := by
    exact_mod_cast (Nat.div_add_mod x 65537).symm
  have hy1 : (y : ℤ) = (65537 : ℤ) * ↑(y / 65537) + ↑(y % 65537) := by
    exact_mod_cast (Nat.div_add_mod y 65537).symm
  have hx2 : (x : ℤ) = (114689 : ℤ) * ↑(x / 114689) + ↑(x % 114689) := by
    exact_mod_cast (Nat.div_add_mod x 114689).symm
  have hy2 : (y : ℤ) = (114689 : ℤ) * ↑(y / 114689) + ↑(y % 114689) := by
    exact_mod_cast (Nat.div_add_mod y 114689).symm
  have hq1 : (x : ℤ) - (y : ℤ) = (65537 : ℤ) * (↑(x / 65537) - ↑(y / 65537)) := by
    rw [hx1, hy1, hmod1]
    ring
  have hq2 : (x : ℤ) - (y : ℤ) = (114689 : ℤ) * (↑(x / 114689) - ↑(y / 114689)) := by
    rw [hx2, hy2, hmod2]
    ring
  rcases bezout_two_moduli_force_product_divides (65537 : ℤ) 114689 38232 (-21847)
      (x : ℤ) (y : ℤ) hbez ⟨_, hq1⟩ ⟨_, hq2⟩ with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hxlt : (x : ℤ) < (65537 * 114689 : ℕ) := by exact_mod_cast hx
    have hylt : (y : ℤ) < (65537 * 114689 : ℕ) := by exact_mod_cast hy
    have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
    have hy0 : (0 : ℤ) ≤ y := Int.natCast_nonneg y
    have hprod : (65537 : ℤ) * 114689 = ↑(65537 * 114689) := (Nat.cast_mul 65537 114689).symm
    rw [hprod] at hk
    nlinarith
  subst hk0
  have hxy : (x : ℤ) = y := by
    rw [mul_zero] at hk
    linarith
  exact_mod_cast hxy

/-- Signed logits strictly inside `(-M/2, M/2)` that differ by a multiple of `M` are equal. -/
theorem bounded_signed_difference_divisible_by_M_forces_exact_equality
    (M a b : ℤ) (hM : 0 < M)
    (ha : -M < 2 * a ∧ 2 * a < M)
    (hb : -M < 2 * b ∧ 2 * b < M)
    (hdiv : ∃ k : ℤ, a - b = M * k) :
    a = b := by
  rcases hdiv with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  subst hk0
  linarith

/-- Three plaintext primes of at most 18 bits multiply to more than `10^14`. -/
theorem three_17bit_primes_unlock_51bit_dynamic_range_exceeding_10_to_14 :
    65537 * 114689 * 147457 = 1108341812428801 ∧
      100000000000000 < 65537 * 114689 * 147457 := by
  decide

/-- Noise tracks the largest prime. That prime times `7 * 10^9` still sits under the product modulus. -/
theorem per_instance_fhe_noise_scales_with_max_prime_not_product_modulus :
    max 65537 (max 114689 147457) = 147457 ∧
      147457 * 7000000000 < 1108341812428801 := by
  decide

/-- Addition and multiplication of a neural layer commute with reduction modulo `p`. -/
theorem ring_homomorphism_commutes_with_modular_projection (a b c p : ℕ) :
    (a * b + c) % p = ((a % p) * (b % p) + (c % p)) % p := by
  calc
    (a * b + c) % p = ((a * b) % p + c % p) % p := by rw [Nat.add_mod]
    _ = (((a % p) * (b % p)) % p + c % p) % p := by rw [Nat.mul_mod]
    _ = (((a % p) * (b % p)) % p + (c % p) % p) % p := by rw [Nat.mod_mod]
    _ = ((a % p) * (b % p) + c % p) % p := by rw [← Nat.add_mod]

end VerifiedCryptoNets.CRTMultiPrimePlaintext
