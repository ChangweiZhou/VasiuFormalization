import RequestProject.Vasiu.OriginalMarkedFamilyMatrix
import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.NativeUnsignedSwapMatrixSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual unchanged-carrier comparison between matrix re-marking by J and
the already defined exchange of the full-three marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T : Type} [CommRing T]

def matrixSwapIso (M : OriginalMarkedFamily T) :
    (M.matrix (unsignedSwapMatrixUnit (ZMod 3))).family.carrier ≅ M.swap.family.carrier := Iso.refl _

theorem matrixSwapIso_marked (M : OriginalMarkedFamily T) :
    OriginalMarkedCarrierComparison (M.matrix (unsignedSwapMatrixUnit (ZMod 3))).family M.swap.family
      (M.matrix (unsignedSwapMatrixUnit (ZMod 3))).first (M.matrix (unsignedSwapMatrixUnit (ZMod 3))).second
      M.swap.first M.swap.second (matrixSwapIso M) := by
  refine ⟨Category.id_comp _, Category.comp_id _, ?_, ?_⟩
  · change (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) M.first M.second
      (unsignedSwapMatrixUnit (ZMod 3)).val).val ≫ 𝟙 _ = M.second.val
    rw [Category.comp_id, M.family.toCommGroupSchemeOver.matrixFirstSection_unsignedSwap
      (𝟙 _) M.first M.second (by decide)]
  · change (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) M.first M.second
      (unsignedSwapMatrixUnit (ZMod 3)).val).val ≫ 𝟙 _ = M.first.val
    rw [Category.comp_id, M.family.toCommGroupSchemeOver.matrixSecondSection_unsignedSwap
      (𝟙 _) M.first M.second (by decide)]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.matrixSwapIso_marked
