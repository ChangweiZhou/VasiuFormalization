import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Dependent marked-family equality transports projected labels exactly
once. The resulting transition equality concerns one SAME-base classifier,
not coefficient base change or a new quotient comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem classifierProjectedSection_eq_of_family_eq
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (L M : OriginalMarkedFamily T) (hLM : L=M)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) L.family.hom)
    (V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) (hUV : HEq U V) :
    (classifierProjectedSection R0 L U).val = (classifierProjectedSection R0 M V).val := by
  cases hLM
  have h : U=V := eq_of_heq hUV
  cases h
  rfl

theorem classifierPrescribedPoint_transition_of_family_eq
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (L M : OriginalMarkedFamily T) (hLM : L=M)
    {i j : UnitDrinfeldLevel R0} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R0 i)
    (E : OriginalPrescribedDrinfeldAlgebra R0 j)
    (U₀ V₀ : SchemeHomOver (𝟙 (Spec (.of T))) L.family.hom)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hU : HEq U₀ (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) U))
    (hV : HEq V₀ (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) V))
    (l : Spec (.of T) ⟶ Spec (.of D.carrier))
    (u : Spec (.of T) ⟶ Spec (.of E.carrier))
    (hl : l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 L).toRingHom))
    (hu : u ≫ E.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
    (hlP : l ≫ D.first.val = (classifierProjectedSection R0 L U₀).val)
    (hlQ : l ≫ D.second.val = (classifierProjectedSection R0 L V₀).val)
    (huP : u ≫ E.first.val = (classifierProjectedSection R0 M U).val)
    (huQ : u ≫ E.second.val = (classifierProjectedSection R0 M V).val) :
    u ≫ originalPrescribedDrinfeldTransitionMap R0 hij hthree D E = l := by
  have hc := congrArg (classifierAlgHom R0) hLM
  have hl' : l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) := by
    rw [← hc]
    exact hl
  exact classifierPrescribedPoint_transition R0 M hij hthree D E _ _ U V rfl rfl l u hl' hu
    (hlP.trans (classifierProjectedSection_eq_of_family_eq R0 L M hLM _ _ hU))
    (hlQ.trans (classifierProjectedSection_eq_of_family_eq R0 L M hLM _ _ hV)) huP huQ
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierPrescribedPoint_transition_of_family_eq
