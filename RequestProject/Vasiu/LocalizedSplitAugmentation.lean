import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Basic

/-! # Extend the actual split augmentation to its point localization

Denominators away from the augmentation kernel map to units in the original
coefficient field. The induced algebra map agrees with the original map on
actual localized elements, splits the scalar inclusion, and has the actual
local maximal ideal as its kernel.
-/

noncomputable section

namespace VasiuICM

variable {B C : Type*} [Field B] [CommRing C] [Algebra B C]
  (σ : C →ₐ[B] B)

local instance : (RingHom.ker σ.toRingHom).IsPrime := RingHom.ker_isPrime σ.toRingHom

theorem augmentationPrimeComplement_mapsToUnits
    (y : (RingHom.ker σ.toRingHom).primeCompl) : IsUnit (σ (y : C)) := by
  have hy : (y : C) ∉ RingHom.ker σ.toRingHom := y.property
  apply isUnit_iff_ne_zero.mpr
  simpa only [RingHom.mem_ker] using! hy

variable (L : Type*) [CommRing L] [Algebra C L] [Algebra B L]
  [IsScalarTower B C L] [IsLocalization.AtPrime L (RingHom.ker σ.toRingHom)]

/-- The canonical extension of the original augmentation to its actual localization. -/
def localizedSplitAugmentation : L →ₐ[B] B :=
  IsLocalization.liftAlgHom (M := (RingHom.ker σ.toRingHom).primeCompl)
    (S := L) (f := σ) (augmentationPrimeComplement_mapsToUnits σ)

@[simp]
theorem localizedSplitAugmentation_algebraMap (c : C) :
    localizedSplitAugmentation σ L (algebraMap C L c) = σ c := by
  change IsLocalization.lift (augmentationPrimeComplement_mapsToUnits σ)
    (algebraMap C L c) = σ c
  exact IsLocalization.lift_eq (augmentationPrimeComplement_mapsToUnits σ) c

/-- The original coefficient scalar inclusion is split by the extended augmentation. -/
theorem localizedSplitAugmentation_scalar (b : B) :
    localizedSplitAugmentation σ L (algebraMap B L b) = b := by
  simpa using! (localizedSplitAugmentation σ L).commutes b

/-- The actual local maximal ideal is the kernel of the extended augmentation. -/
theorem localizedSplitAugmentation_ker [IsLocalRing L] :
    RingHom.ker (localizedSplitAugmentation σ L).toRingHom = IsLocalRing.maximalIdeal L := by
  apply (IsLocalRing.isMaximal_iff L).mp
  apply RingHom.ker_isMaximal_of_surjective (localizedSplitAugmentation σ L).toRingHom
  intro b
  exact ⟨algebraMap B L b, localizedSplitAugmentation_scalar σ L b⟩

end VasiuICM

#print axioms VasiuICM.localizedSplitAugmentation
#print axioms VasiuICM.localizedSplitAugmentation_algebraMap
#print axioms VasiuICM.localizedSplitAugmentation_ker
