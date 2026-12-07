/-!
# Single-modulus plaintext wraparound classification-flip counterexample

CryptoNets (Dowlin, Gilad-Bachrach, Laine, Lauter, Naehrig & Wernsing, ICML 2016)
evaluates the network over a Chinese-Remainder plaintext modulus large enough to
hold the integer logits after two square activations. A single 16-bit plaintext
prime is too small: the true argmax class can wrap below a smaller logit.
-/

namespace VerifiedCryptoNets.CryptoNetsSoundnessExtractor

/-- After two squares the true logits satisfy `50000 < 70000`, so class 1 wins.
Modulo the single 16-bit prime `65537`, class 1 wraps to `4463` and falls below
the residue of class 0, so argmax flips. -/
theorem single_16bit_fhe_modulus_overflows_after_two_squares_flipping_true_argmax_class :
    50000 < 70000 ∧ (70000 % 65537) < (50000 % 65537) ∧ 70000 % 65537 = 4463 := by
  decide

/-- The two-prime CRT modulus `65537 * 114689 = 7516372993` still contains both
logits, so the true order `50000 < 70000` survives reduction. -/
theorem crt_two_prime_modulus_7516372993_preserves_exact_true_argmax :
    50000 % 7516372993 = 50000 ∧
      70000 % 7516372993 = 70000 ∧
      (50000 % 7516372993) < (70000 % 7516372993) := by
  decide

/-- Starting from a 10-bit activation `x = 1000`, two squares produce `10^12`,
which already exceeds the 16-bit plaintext prime `65537`. -/
theorem bitwidth_quadruples_across_two_square_layers :
    ((1000 : Nat) ^ 2) ^ 2 = 1000000000000 ∧ 65537 < 1000000000000 := by
  decide

/-- Truncating integer division by the pool window before the square sends the
signal `1 + 1 + 1` to `0`. Sum-pooling first keeps the square equal to `9`. -/
theorem premature_integer_division_pooling_destroys_sub_unit_signal_before_squaring :
    ((1 + 1 + 1) / 4) ^ 2 = 0 ∧ (1 + 1 + 1) ^ 2 = 9 := by
  decide

end VerifiedCryptoNets.CryptoNetsSoundnessExtractor
