# Verified CryptoNets Homomorphic Neural Network Inference in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-cryptonets/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-cryptonets/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *CryptoNets: Applying Neural Networks to Encrypted Data with High Throughput and Accuracy* by Nathan Dowlin, Ran Gilad-Bachrach, Kim Laine, Kristin Lauter, Michael Naehrig, and John Wernsing (33rd International Conference on Machine Learning — ICML 2016, PMLR Vol. 48, pp. 201–210), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **CryptoNets** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Denominator-Folding Across Square & Linear Layers (`SquareActivationDepth.lean`)**: Proves over `[CommRing R]` that postponing average-pooling scaling `(1/s)` past `x ↦ x^2` scales logits by an exact known positive power `s^2` (`(s · x)^2 = s^2 · x^2`, preserving `argmax` class rankings without a single FHE division!).
- **CRT Multi-Prime Dynamic Range Expansion (`CRTMultiPrimePlaintext.lean`)**: Proves `m` pairwise coprime small FHE plaintext primes `(p_1, ..., p_m)` uniquely determine every integer intermediate in `[-∏ p_j / 2, ∏ p_j / 2)` while keeping per-instance FHE noise proportional to `max_j p_j` rather than `∏_j p_j`!
- **`N`-Image Slot-Across-Batch Independence (`SIMDBatchSlotThroughput.lean`)**: Proves componentwise ring addition and multiplication on `N`-slot batch vectors `(v_0, ..., v_{N-1})` evaluates `N` completely isolated neural inferences in the cost of `1` polynomial evaluation.
- **Single-Prime Plaintext Wraparound Classification Flip Counterexample (`CryptoNetsSoundnessExtractor.lean`)**: Machine-checks how two successive square activations overflow a single `16`-bit plaintext modulus `t = 65537` (`flipping argmax between class 0 and class 1`), whereas CRT across `(65537, 114689, 147457)` preserves exact uncorrupted integer logits!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| CryptoNets' foundational ICML'16 algebraic insight (`replacing non-polynomial ReLU/Sigmoid with degree-2 square activation x ↦ x^2`!): keeping each activation layer at multiplicative depth `1` (`total circuit degree 2^L` across `L` square layers) and folding scaled mean-pooling denominators `1/k` into the final linear layer's integer weights so **zero homomorphic divisions** occur inside YASHE/BFV! | `scaled_input_through_square_activation_factors_exact_k_squared`, `two_stacked_square_layers_have_exact_polynomial_degree_four`, `positive_scale_factor_preserves_argmax_classification_order`, `square_activation_nonnegative_over_integers`, `l_square_layers_multiplicative_depth_equals_l` | [`SquareActivationDepth.lean`](VerifiedCryptoNets/SquareActivationDepth.lean) |
| CryptoNets' Chinese Remainder Theorem (`CRT`) multi-modulus plaintext decomposition (`t = p_1 · p_2 · ... · p_m`): running `m` independent small-plaintext-modulus FHE evaluations mod `p_j` (`each keeping noise growth minimal!`) while reconstructing exact huge integer dot-products up to `∏_{j=1}^m p_j > 2^{80}` without modular wraparound! | `bezout_two_moduli_force_product_divides`, `coprime_two_prime_crt_uniqueness_on_bounded_logits`, `bounded_signed_difference_divisible_by_M_forces_exact_equality`, `three_17bit_primes_unlock_51bit_dynamic_range_exceeding_10_to_14`, `per_instance_fhe_noise_scales_with_max_prime_not_product_modulus`, `ring_homomorphism_commutes_with_modular_projection` | [`CRTMultiPrimePlaintext.lean`](VerifiedCryptoNets/CRTMultiPrimePlaintext.lean) |
| Packing `N = 4096` (or `8192`) independent patient/MNIST images into the `N` CRT slots of ONE polynomial ring ciphertext (`1` pixel ciphertext per image coordinate across `4096` images — `58,982` predictions/hour with `0` cross-image slot leakage!) | `cross_batch_simd_evaluates_each_patient_image_independently_with_zero_cross_talk`, `cross_batch_packing_requires_zero_galois_automorphism_rotations`, `amortized_homomorphic_mul_per_prediction_drops_4096x`, `cryptonets_58982_predictions_per_hour_throughput_math`, `modifying_other_batch_slot_leaves_target_slot_invariant` | [`SIMDBatchSlotThroughput.lean`](VerifiedCryptoNets/SIMDBatchSlotThroughput.lean) |
| TWO classic ICML'16 counterexamples: (1) **Single-Modulus Plaintext Overflow Wraparound** (`accumulating 5 layers of squaring `((x · w)^2 · w_2)^2` grows integer magnitudes to `10^{18}+`, wrapping modulo a single 20-bit FHE plaintext modulus `t = 1099511627776` or `65537` and flipping positive class logits negative!`!), and (2) **Unfolded Intermediate Average-Pooling Integer-Division Loss**! | `single_16bit_fhe_modulus_overflows_after_two_squares_flipping_true_argmax_class`, `crt_two_prime_modulus_7516372993_preserves_exact_true_argmax`, `bitwidth_quadruples_across_two_square_layers`, `premature_integer_division_pooling_destroys_sub_unit_signal_before_squaring` | [`CryptoNetsSoundnessExtractor.lean`](VerifiedCryptoNets/CryptoNetsSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why CryptoNets Packs `4,096` Different Images Into `1` Pixel Ciphertext Instead of `784` Pixels of `1` Image! ([`SIMDBatchSlotThroughput.lean`](VerifiedCryptoNets/SIMDBatchSlotThroughput.lean))**:
   - **Open Problem During Verification**: Packing `784` pixels of *one* image into the `4,096` SIMD slots of a single ciphertext requires expensive homomorphic Galois slot-rotations on every matrix-vector product (`each rotation costing key-switching noise and milliseconds`).
   - **Our Solution**: CryptoNets transposes the batch dimension into the SIMD slots (` ciphertext i holds pixel i of 4,096 distinct images `), turning every convolution and dense layer into **pure rotation-free scalar-ciphertext multiplications and additions** (`0` Galois key-switches)!
2. **Why Multi-Layer Square Activations Force `80+`-Bit Plaintext Dynamic Range Solved Only via CRT ([`CryptoNetsSoundnessExtractor.lean`](VerifiedCryptoNets/CryptoNetsSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Squaring doubles bit-width at every nonlinear layer (`b → 2b → 4b` bits), rapidly exceeding the `20`-bit noise ceiling of a single leveled-FHE plaintext modulus `t`.
   - **Our Solution**: Splitting plaintext arithmetic across coprime small moduli `(p_1, ..., p_m)` via CRT gives `∑ log_2 p_j > 80` bits of exact integer dynamic range while each FHE instance only pays noise `O(p_j)`!

## Scope

This repository mechanizes CryptoNets' denominator-folded `x ↦ x^2` `argmax` invariance, multi-prime CRT dynamic-range expansion vs per-prime FHE noise bounding, rotation-free cross-batch SIMD slot isolation, and single-modulus plaintext-overflow counterexamples.

## Axiom Audit

[`VerifiedCryptoNets/Audit/Axioms.lean`](VerifiedCryptoNets/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCryptoNets/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_cryptonets,
  author       = {Xu, Hao},
  title        = {{Verified CryptoNets}: A {Lean~4} Formalization of Square-Activation Multiplicative-Depth Bounding, Chinese Remainder Theorem (CRT) Multi-Prime Plaintext Overflow Elimination, SIMD Slot-Across-Batch Throughput Packing, and Single-Modulus Wraparound Corruption Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-cryptonets}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *CryptoNets: Applying Neural Networks to Encrypted Data with High Throughput and Accuracy* by Nathan Dowlin, Ran Gilad-Bachrach, Kim Laine, Kristin Lauter, Michael Naehrig, and John Wernsing (33rd International Conference on Machine Learning — ICML 2016, PMLR Vol. 48, pp. 201–210). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
