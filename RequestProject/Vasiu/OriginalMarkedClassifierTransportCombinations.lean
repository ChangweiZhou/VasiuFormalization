import RequestProject.Vasiu.OriginalMarkedClassifierMultiplicationReadback
import RequestProject.Crystalline.DrinfeldSectionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Linear combinations through the SAME chosen classifier isomorphism.
Group preservation comes from its produced pointed comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierTransport_linComb (a b : ℕ)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    classifierTransportSection R0 M
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) U V a b) =
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
      (𝟙 _) (classifierTransportSection R0 M U) (classifierTransportSection R0 M V) a b := by
  let G := M.family.toCommGroupSchemeOver
  let H := (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver
  let f : G.overObj ⟶ H.overObj := Over.homMk (classifierPullbackIso R0 M).hom
    (classifierPullbackIso_spec R0 M).1
  letI : IsMonHom f := M.family.pointedMorphism_isMonHom H (classifierPullbackIso R0 M).hom
    (classifierPullbackIso_spec R0 M).1 (classifierPullbackIso_spec R0 M).2.1
  apply (schemeHomOverEquivOverHom (𝟙 _) H.hom).injective
  change schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) U V a b) ≫ f =
    schemeHomOverToOverHom (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      (classifierTransportSection R0 M U) (classifierTransportSection R0 M V) a b)
  rw [G.toAnthropicRelativeGroupLaw_linComb, H.toAnthropicRelativeGroupLaw_linComb]
  change (((schemeHomOverToOverHom U)^a) * ((schemeHomOverToOverHom V)^b)) ≫ f =
    ((schemeHomOverToOverHom U ≫ f)^a) * ((schemeHomOverToOverHom V ≫ f)^b)
  simp only [MonObj.mul_comp, MonObj.pow_comp]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierTransport_linComb
