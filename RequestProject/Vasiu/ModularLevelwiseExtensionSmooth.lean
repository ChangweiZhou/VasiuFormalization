import RequestProject.Vasiu.ModularLevelwiseExtensionNormal
import RequestProject.Bridge.Stacks
import RequestProject.Conditional.HealthyRegularScheme
import RequestProject.Vasiu.StandardModularHeckePrimeToPModel

/-!
# The level-wise extension clause of the modular tower, for smooth and healthy regular test schemes

`modularLevelwiseExtension_smooth` proves `ModularLevelwiseExtension p hp hp5` for the class of all
smooth schemes over `ℤ_(p)`, with no hypothesis left. Smooth schemes over a discrete valuation ring
are flat, locally noetherian and normal; normality comes from Stacks through
`RequestProject/Bridge/Stacks.lean`.

`modularLevelwiseExtension_healthyRegular` proves it for every test class of Vasiu's healthy regular
schemes. Only regularity, normality and flatness are used, not the extension of abelian schemes.
Faltings' theorem is still needed to know that smooth schemes are healthy, that is, to *form* the
test class `healthyRegularTestClass`.

`modular_targetMSpine_sourceFaithful_smooth` is the modular endpoint with this input removed. Its
remaining hypotheses are the identification of the generic fibre with an independently given
`V` and the equivariance; they are not proved here, so M1 is not complete.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance smoothExtensionTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance smoothExtensionTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

/-- **The level-wise extension clause of the modular tower holds for all smooth test schemes.** -/
theorem modularLevelwiseExtension_smooth :
    ModularLevelwiseExtension p hp hp5
      (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) := by
  refine modularLevelwiseExtension_of_normal p hp hp5 _ (fun {Y} fY h => ?_) (fun {Y} fY h => ?_)
    (fun {Y} fY h y =>
      StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr _ fY h y)
  · have : Smooth fY := h
    have : IsLocallyNoetherian (baseScheme ((basePrime p hp).localRing)) :=
      isLocallyNoetherian_Spec.mpr
        (inferInstanceAs (IsNoetherianRing ((basePrime p hp).localRing)))
    exact LocallyOfFiniteType.isLocallyNoetherian fY
  · have : Smooth fY := h
    infer_instance

/-- The level-wise extension clause for Vasiu's healthy regular schemes [Va3, 3.2.1 2)]. -/
theorem modularLevelwiseExtension_healthyRegular
    (T : HealthyRegularTestClass ((basePrime p hp).localRing))
    (hT : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
      T.IsHealthyRegular fY → IsHealthyRegular fY) :
    ModularLevelwiseExtension p hp hp5 T :=
  modularLevelwiseExtension_of_normal p hp hp5 T (fun fY h => (hT fY h).1.1)
    (fun fY h => (hT fY h).2.2.1) (fun fY h => (hT fY h).2.1)

/-- **The full modular model has the extension property for all smooth test schemes.** -/
theorem modularFull_extensionProperty_smooth :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      (modularFullStructure p hp) :=
  modularFull_extensionProperty p hp hp5 _ (modularLevelwiseExtension_smooth p hp hp5)

/-- The modular endpoint for smooth test schemes, from the generic identification alone. -/
theorem modular_targetMSpine_sourceFaithful_smooth
    {V : Scheme.{0}} (v : V ⟶ genericBase ((basePrime p hp).localRing))
    (genericIso : genericFibre (modularFullStructure p hp) ≅ V)
    (genericIso_over : genericIso.hom ≫ v = genericFibreStruct (modularFullStructure p hp))
    (genericAction :
      GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) →* AutOver v)
    (genericIso_equivariant :
      ∀ γ : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp),
        genericFibreMap (modularFullAction p hp hp5 γ).toHom
            (AutOver.toHom_over (modularFullAction p hp hp5 γ)) ≫ genericIso.hom =
          genericIso.hom ≫ (genericAction γ).toHom) :
    TargetMConclusionSourceFaithful
      ({ fullTower := modularFullPrimeToPICM p hp hp5 _ (modularLevelwiseExtension_smooth p hp hp5)
         genericIso := genericIso
         genericIso_over := genericIso_over
         genericAction := genericAction
         genericIso_equivariant := genericIso_equivariant } :
        TargetMSourceFaithfulInput
          (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
          ((basePrime p hp).localRing) _ V v) :=
  modular_targetMSpine_sourceFaithful p hp hp5 _ (modularLevelwiseExtension_smooth p hp hp5)
    v genericIso genericIso_over genericAction genericIso_equivariant

end VasiuICM
#print axioms VasiuICM.modularLevelwiseExtension_smooth
#print axioms VasiuICM.modularLevelwiseExtension_healthyRegular
#print axioms VasiuICM.modularFull_extensionProperty_smooth
#print axioms VasiuICM.modular_targetMSpine_sourceFaithful_smooth
