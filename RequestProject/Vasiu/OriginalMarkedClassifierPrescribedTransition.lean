import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Divisibility compatibility of actual prescribed points for one FIXED
marked family and its SAME classifier. Equality is forced by the two
literal generator readbacks and actual transition formulas. This receiver
does not compare separately constructed quotients or different source rings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem classifierPrescribedPoint_transition
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (M : OriginalMarkedFamily T)
    {i j : UnitDrinfeldLevel R0} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R0 i)
    (E : OriginalPrescribedDrinfeldAlgebra R0 j)
    (U₀ V₀ U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hU : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) U = U₀)
    (hV : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) V = V₀)
    (l : Spec (.of T) ⟶ Spec (.of D.carrier))
    (u : Spec (.of T) ⟶ Spec (.of E.carrier))
    (hl : l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
    (hu : u ≫ E.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
    (hlP : l ≫ D.first.val = (classifierProjectedSection R0 M U₀).val)
    (hlQ : l ≫ D.second.val = (classifierProjectedSection R0 M V₀).val)
    (huP : u ≫ E.first.val = (classifierProjectedSection R0 M U).val)
    (huQ : u ≫ E.second.val = (classifierProjectedSection R0 M V).val) :
    u ≫ originalPrescribedDrinfeldTransitionMap R0 hij hthree D E = l := by
  letI : Algebra (CoordinateRing R0) T := (classifierAlgHom R0 M).toRingHom.toAlgebra
  let G := (universalAbelianScheme R0).toCommGroupSchemeOver
  have hUP : (classifierProjectedSection R0 M U₀).val =
      (classifierProjectedSection R0 M U).val ≫ G.mulByN (j.val/i.val) := by
    rw [← hU, classifierProjected_nsmul, G.native_nsmul_val]
  have hVQ : (classifierProjectedSection R0 M V₀).val =
      (classifierProjectedSection R0 M V).val ≫ G.mulByN (j.val/i.val) := by
    rw [← hV, classifierProjected_nsmul, G.native_nsmul_val]
  apply D.points_ext
    (u ≫ originalPrescribedDrinfeldTransitionMap R0 hij hthree D E) l
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_over]
    exact hu
  · exact hl
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_first,
      G.native_nsmul_val, ← Category.assoc, huP, hlP]
    exact hUP.symm
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_second,
      G.native_nsmul_val, ← Category.assoc, huQ, hlQ]
    exact hVQ.symm
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierPrescribedPoint_transition
