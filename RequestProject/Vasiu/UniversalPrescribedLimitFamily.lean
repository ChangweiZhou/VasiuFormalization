import RequestProject.Vasiu.UniversalPrescribedLimitMarkings
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! The actual original universal elliptic family pulled back to the actual
affine inverse limit. Its finite-level full bases are produced on this ONE
family; coherence is equality of native group sections, not a replacement by
unrelated models. No extension-property assertion is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM

 theorem CommGroupSchemeOver.baseChangeProjectSection_injective_native
    {R B : Type} [CommRing R] [CommRing B]
    (G : CommGroupSchemeOver (Spec (.of R))) (g : Spec (.of B) ⟶ Spec (.of R)) :
    Function.Injective (G.baseChangeProjectSection g) := by
  intro P Q h
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg Subtype.val h
  · exact P.property.trans Q.property.symm

namespace StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedLimitAbelianScheme : AbelianSchemeCore (prescribedThreePowerLimitScheme R) :=
  (universalAbelianScheme R).baseChange (prescribedThreePowerLimitBase R)

def prescribedLimitFamilyFirst (r : ℕ) :
    SchemeHomOver (𝟙 (prescribedThreePowerLimitScheme R)) (prescribedLimitAbelianScheme R).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.baseChangeLiftSection
    (prescribedThreePowerLimitBase R) (prescribedLimitFirst R r)

def prescribedLimitFamilySecond (r : ℕ) :
    SchemeHomOver (𝟙 (prescribedThreePowerLimitScheme R)) (prescribedLimitAbelianScheme R).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.baseChangeLiftSection
    (prescribedThreePowerLimitBase R) (prescribedLimitSecond R r)

theorem prescribedLimitFamily_isDrinfeldBasis (r : ℕ) :
    (prescribedLimitAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
      (𝟙 _) (prescribedLimitFamilyFirst R r) (prescribedLimitFamilySecond R r) :=
  (prescribedLimit_isDrinfeldBasis R r).actualBaseChange
    (universalAbelianScheme R).toCommGroupSchemeOver (prescribedThreePowerLimitBase R)
    _ (prescribedLimitFirst R r) (prescribedLimitSecond R r)

theorem prescribedLimitAbelianScheme_relativeDimension :
    SmoothOfRelativeDimension 1 (prescribedLimitAbelianScheme R).hom := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  change SmoothOfRelativeDimension 1
    (pullback.snd (universalAbelianScheme R).hom (prescribedThreePowerLimitBase R))
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
    (projectiveCurveToBase_smoothOfRelativeDimension R)

theorem prescribedLimitFamilyFirst_coherence {i j : ℕ} (h : i ≤ j) :
    prescribedLimitFamilyFirst R i =
      (prescribedLimitAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (3^(j-i)) (prescribedLimitFamilyFirst R j) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := prescribedThreePowerLimitBase R
  change G.baseChangeLiftSection g (prescribedLimitFirst R i) =
    (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^(j-i))
      (G.baseChangeLiftSection g (prescribedLimitFirst R j))
  apply G.baseChangeProjectSection_injective_native g
  rw [G.baseChangeProjectSection_lift,G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift]
  exact prescribedLimitFirst_coherence R h

theorem prescribedLimitFamilySecond_coherence {i j : ℕ} (h : i ≤ j) :
    prescribedLimitFamilySecond R i =
      (prescribedLimitAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (3^(j-i)) (prescribedLimitFamilySecond R j) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := prescribedThreePowerLimitBase R
  change G.baseChangeLiftSection g (prescribedLimitSecond R i) =
    (G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (3^(j-i))
      (G.baseChangeLiftSection g (prescribedLimitSecond R j))
  apply G.baseChangeProjectSection_injective_native g
  rw [G.baseChangeProjectSection_lift,G.baseChangeProjectSection_nsmul,G.baseChangeProjectSection_lift]
  exact prescribedLimitSecond_coherence R h

theorem prescribedLimitFamilyFirst_project (r : ℕ) :
    (prescribedLimitFamilyFirst R r).val ≫
      pullback.fst (universalAbelianScheme R).hom (prescribedThreePowerLimitBase R) =
      (prescribedLimitFirst R r).val :=
  congrArg Subtype.val ((universalAbelianScheme R).toCommGroupSchemeOver.baseChangeProjectSection_lift
    (prescribedThreePowerLimitBase R) (prescribedLimitFirst R r))

theorem prescribedLimitFamilySecond_project (r : ℕ) :
    (prescribedLimitFamilySecond R r).val ≫
      pullback.fst (universalAbelianScheme R).hom (prescribedThreePowerLimitBase R) =
      (prescribedLimitSecond R r).val :=
  congrArg Subtype.val ((universalAbelianScheme R).toCommGroupSchemeOver.baseChangeProjectSection_lift
    (prescribedThreePowerLimitBase R) (prescribedLimitSecond R r))

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFamily_isDrinfeldBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitAbelianScheme_relativeDimension
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFamilyFirst_coherence
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFamilySecond_coherence
