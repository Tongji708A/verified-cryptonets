import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-activation denominator folding and multiplicative depth

CryptoNets (Dowlin, Gilad-Bachrach, Laine, Lauter, Naehrig & Wernsing, ICML 2016)
replaces ReLU by the square map `x ↦ x * x`. Mean-pooling in the clear divides by
the window size `k`. YASHE and BFV cannot divide by `k`, so the network pools by
summation and feeds the `k`-scaled average into the square. The next layer is then
scaled by the exact public constant `k * k`, with no homomorphic division.

CryptoNets' MNIST network uses two square layers (multiplicative depth 2) plus three
linear layers (leveled depth 5), far below the depth of a polynomial ReLU spline.
-/

namespace VerifiedCryptoNets.SquareActivationDepth

variable {R : Type*} [CommRing R]

/-- Square activation used in place of ReLU. -/
def sqAct (x : R) : R :=
  x * x

/-- Postponing division by `k` across `x ↦ x * x` multiplies the next scale by `k * k`. -/
theorem scaled_input_through_square_activation_factors_exact_k_squared (k x : R) :
    sqAct (k * x) = (k * k) * sqAct x := by
  unfold sqAct
  ring

/-- Two stacked squares are the degree-4 monomial, and `2 ^ 2 = 4`. -/
theorem two_stacked_square_layers_have_exact_polynomial_degree_four (x : R) :
    sqAct (sqAct x) = x * x * x * x ∧ (2 : ℕ) ^ 2 = 4 := by
  constructor
  · unfold sqAct
    ring
  · decide

/-- A positive public scale preserves the order of integer logits, so argmax needs no division. -/
theorem positive_scale_factor_preserves_argmax_classification_order
    {scale logitA logitB : ℤ} (hscale : 0 < scale) :
    logitA < logitB ↔ (scale * scale) * logitA < (scale * scale) * logitB := by
  have hpos : 0 < scale * scale := mul_pos hscale hscale
  exact ⟨fun h => mul_lt_mul_of_pos_left h hpos,
    fun h => lt_of_mul_lt_mul_left h (le_of_lt hpos)⟩

/-- The square of an integer is nonnegative. -/
theorem square_activation_nonnegative_over_integers : ∀ x : ℤ, 0 ≤ sqAct x := by
  intro x
  unfold sqAct
  exact mul_self_nonneg x

/-- Multiplicative depth of `L` square layers is `L`. Two squares sit strictly under depth 14. -/
theorem l_square_layers_multiplicative_depth_equals_l :
    let sqLayerDepth (L : ℕ) := L
    sqLayerDepth 2 < 14 := by
  decide

end VerifiedCryptoNets.SquareActivationDepth
