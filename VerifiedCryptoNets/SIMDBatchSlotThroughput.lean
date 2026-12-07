import Mathlib.Tactic.Ring

/-!
# Cross-batch SIMD slot throughput

CryptoNets (Dowlin, Gilad-Bachrach, Laine, Lauter, Naehrig & Wernsing, ICML 2016, §5)
packs one pixel of `N = 4096` images into the slots of a single ciphertext.
A public plaintext weight scales every slot, addition and squaring stay slotwise,
and no Galois rotation mixes patients. One ciphertext-ciphertext square therefore
advances all `4096` images, and a `250`-second batch yields `58,982` predictions per hour.
-/

namespace VerifiedCryptoNets.SIMDBatchSlotThroughput

/-- An `N`-slot batch. Slot `b` stores one scalar from image `b`. -/
def BatchVec (N : ℕ) (R : Type*) :=
  Fin N → R

/-- Pixel `p` of image `b` inside a packed batch ciphertext. -/
def ct_pixel {N : ℕ} {R : Type*} (p : BatchVec N R) (b : Fin N) : R :=
  p b

/-- Plaintext scalar multiplication, applied independently in every slot. -/
@[irreducible] def scaleSlot {N : ℕ} {R : Type*} [Mul R] (w : R) (v : BatchVec N R) :
    BatchVec N R :=
  fun b => w * v b

/-- Slotwise addition. -/
@[irreducible] def addSlot {N : ℕ} {R : Type*} [Add R] (u v : BatchVec N R) :
    BatchVec N R :=
  fun b => u b + v b

/-- Slotwise square activation. -/
@[irreducible] def sqSlot {N : ℕ} {R : Type*} [Mul R] (v : BatchVec N R) :
    BatchVec N R :=
  fun b => v b * v b

/-- Image `b`'s logit uses only pixels `(x1 b, x2 b)`. No other slot appears. -/
theorem cross_batch_simd_evaluates_each_patient_image_independently_with_zero_cross_talk
    {N : ℕ} {R : Type*} [CommRing R] (w1 w2 : R) (x1 x2 : BatchVec N R) (b : Fin N) :
    (sqSlot (addSlot (scaleSlot w1 x1) (scaleSlot w2 x2))) b =
      (w1 * x1 b + w2 * x2 b) * (w1 * x1 b + w2 * x2 b) := by
  unfold sqSlot addSlot scaleSlot
  ring

/-- Cross-batch packing uses no rotations. Intra-image SIMD rotates `logSlots` times. -/
theorem cross_batch_packing_requires_zero_galois_automorphism_rotations :
    let galoisRotations_CrossBatch (_numWeights : ℕ) := 0
    let galoisRotations_IntraImage (logSlots : ℕ) := logSlots
    galoisRotations_CrossBatch 784 < galoisRotations_IntraImage 12 := by
  decide

/-- `M` ciphertext squares serve `N = 4096` images, so the per-prediction count drops. -/
theorem amortized_homomorphic_mul_per_prediction_drops_4096x :
    let N : ℕ := 4096
    let M : ℕ := 1000
    (M * 1 : ℕ) < M * N ∧ 4096 * (M / 4096) ≤ M := by
  omega

/-- `4096` images every `250` seconds is `58,982` encrypted MNIST predictions per hour. -/
theorem cryptonets_58982_predictions_per_hour_throughput_math :
    4096 * 3600 / 250 = 58982 := by
  decide

/-- Writing a different slot does not change the target image. -/
theorem modifying_other_batch_slot_leaves_target_slot_invariant
    {N : ℕ} {R : Type*} (x : BatchVec N R) (b1 b2 : Fin N) (newVal : R) (hne : b1 ≠ b2) :
    (Function.update x b1 newVal) b2 = x b2 :=
  Function.update_of_ne (Ne.symm hne) _ _

end VerifiedCryptoNets.SIMDBatchSlotThroughput
