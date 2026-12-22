import RequestProject.Vasiu.OriginalMarkedFamilyMatrix
import RequestProject.Vasiu.OriginalMarkedLiftSectionCombinations
import RequestProject.Vasiu.OriginalPointedMorphismSectionCombinations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Matrix re-marking of an actual base-change marked comparison. The carrier
isomorphism is unchanged; both ordered columns are transported using its
proved pointed group morphism and the literal base-change section lift. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T U : Type} [CommRing T] [CommRing U]

def matrixBaseChangeIso (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    (L.matrix A).family.carrier ≅ ((M.matrix A).baseChange phi).family.carrier := e

theorem markedComparison_matrixBaseChange (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (he : OriginalMarkedCarrierComparison L.family (M.baseChange phi).family
      L.first L.second (M.baseChange phi).first (M.baseChange phi).second e)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    OriginalMarkedCarrierComparison (L.matrix A).family ((M.matrix A).baseChange phi).family
      (L.matrix A).first (L.matrix A).second
      ((M.matrix A).baseChange phi).first ((M.matrix A).baseChange phi).second
      (matrixBaseChangeIso M L phi e A) := by
  refine ⟨he.1, he.2.1, ?_, ?_⟩
  · have hh := L.family.pointedMorphism_linComb (M.baseChange phi).family.toCommGroupSchemeOver
      e.hom he.1 he.2.1 L.first L.second (M.baseChange phi).first (M.baseChange phi).second
      he.2.2.1 he.2.2.2 (A.val 0 0).val (A.val 1 0).val
    change (L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      L.first L.second (A.val 0 0).val (A.val 1 0).val).val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi))
        (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
          M.first M.second (A.val 0 0).val (A.val 1 0).val)).val
    rw [M.family.localMarkedLiftSection_linComb]
    exact hh
  · have hh := L.family.pointedMorphism_linComb (M.baseChange phi).family.toCommGroupSchemeOver
      e.hom he.1 he.2.1 L.first L.second (M.baseChange phi).first (M.baseChange phi).second
      he.2.2.1 he.2.2.2 (A.val 0 1).val (A.val 1 1).val
    change (L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      L.first L.second (A.val 0 1).val (A.val 1 1).val).val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi))
        (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
          M.first M.second (A.val 0 1).val (A.val 1 1).val)).val
    rw [M.family.localMarkedLiftSection_linComb]
    exact hh

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.markedComparison_matrixBaseChange
