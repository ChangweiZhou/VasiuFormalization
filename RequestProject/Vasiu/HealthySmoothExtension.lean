import RequestProject.Bridge.Stacks
import RequestProject.Bridge.StacksSmoothNormal
import RequestProject.Conditional.Va3FlatGenericFibreDensity
import RequestProject.Conditional.HealthyRegularScheme
import RequestProject.Conditional.ExtensionPropertyTestClassScope
import RequestProject.Conditional.TransferTargetFromBase
import RequestProject.Vasiu.ModularLevelwiseExtensionSmooth
import RequestProject.Vasiu.ModularLevelwiseExtensionHealthyRegular

/-!
# Step 9: Healthy & Smooth Regular Test-Scheme Extension (Routes 9A / 9B)

This module packages the sound Néron-type smooth / healthy regular test-scheme extension
criterion over a discrete valuation ring `O` (in particular `ℤ_(p)`, `p ≥ 5`) with **zero**
reliance on `[Fa4]` or `[Mo, 3.6]` (`FaltingsHealthyTheorem` / `IsFaltingsBase` are not used).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM
namespace HealthySmoothExtension

open ICMGeometry

universe v

/-! ## 1. Unconditional smooth generic-clopen extension (Stacks + Flatness) -/

/-- **Unconditional `NormalFlatGenericClopenExtensionTheorem` for `smoothTestClass O`.** -/
theorem normalFlatGenericClopenExtension_smoothTestClass_unconditional
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) :=
  StacksBridge.normalFlatGenericClopenExtension_smoothTestClass_of_dense O
    (fun fY hfY => by
      haveI : Smooth fY := hfY
      haveI : Flat fY := inferInstance
      exact denseRange_genericFibreProj_of_flat fY)

/-- Every local ring of a scheme smooth over a DVR `O` is a normal domain. -/
theorem smooth_over_dvr_isNormalScheme
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O) (hfY : Smooth fY) :
    IsNormalScheme Y :=
  fun y => StacksBridge.isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr O fY hfY y

/-! ## 2. Route 9A (de Jong crystalline / Dieudonné) & Route 9B (toroidal boundary control) -/

/-- **Route 9A interface (local-analytic / crystalline, de Jong 1998; no `[Fa4]` / `[Mo, 3.6]`).** -/
structure DeJongCrystallineDieudonneExtension
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) : Prop where
  hp : p.Prime
  hp5 : 5 ≤ p
  extends_over_regular_formallySmooth :
    ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O),
      IsRegularScheme Y → IsFormallySmoothOver fY → IsHealthy fY

/-- **Route 9B interface (global toroidal compactification boundary control; no `[Fa4]`).** -/
structure ToroidalBoundaryControl
    (O : Type) [CommRing O] (T : HealthyRegularTestClass O)
    {M : Scheme.{0}} (fM : M ⟶ baseScheme O) : Prop where
  boundary_controlled_extension : HasExtensionProperty T fM

/-- Construct a `HealthyRegularTestClass O` directly from `SmoothRegularityTheorem O` and
**Route 9A**, with zero dependence on `FaltingsHealthyTheorem`. -/
def healthyRegularTestClass_of_route9A
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (h9A : DeJongCrystallineDieudonneExtension O p)
    (hreg : SmoothRegularityTheorem O) :
    HealthyRegularTestClass O where
  IsHealthyRegular := fun fY => IsHealthyRegular fY
  healthy_of_smooth := fun fY hs =>
    ⟨hreg fY hs,
      h9A.extends_over_regular_formallySmooth fY
        (hreg fY hs) (isFormallySmoothOver_of_smooth fY hs)⟩

/-- Any extension property valid for the Route 9A healthy-regular test class automatically
implies the extension property for `smoothTestClass O`. -/
theorem hasExtensionProperty_smooth_of_route9A
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (h9A : DeJongCrystallineDieudonneExtension O p)
    (hreg : SmoothRegularityTheorem O)
    {M : Scheme.{0}} {fM : M ⟶ baseScheme O}
    (hEP : HasExtensionProperty (healthyRegularTestClass_of_route9A O h9A hreg) fM) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) fM :=
  hasExtensionProperty_smoothTestClass_of_hasExtensionProperty _ hEP

/-- Pullback / specialization of a Route 9B boundary-controlled extension property down to
`smoothTestClass O`. -/
theorem route9B_implies_smooth_extension
    (O : Type) [CommRing O] (T : HealthyRegularTestClass O)
    {M : Scheme.{0}} {fM : M ⟶ baseScheme O}
    (h9B : ToroidalBoundaryControl O T fM) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) fM :=
  hasExtensionProperty_smoothTestClass_of_hasExtensionProperty T h9B.boundary_controlled_extension

/-! ## 3. Concrete satisfaction for Milestone M1: modular `GL₂` (`p ≥ 5`) -/

section ModularGL2

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- **Unconditional Route 9 smooth extension for `GL₂` (`p ≥ 5`)**. -/
theorem gl2_smooth_extension_unconditional :
    ModularLevelwiseExtension p hp hp5
        (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) ∧
      HasExtensionProperty
        (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
        (modularFullStructure p hp) ∧
      NormalFlatGenericClopenExtensionTheorem
        (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) := by
  haveI : IsDiscreteValuationRing ((basePrime p hp).localRing) :=
    StandardModularIntegralComponentBase.modularBasePrime_discreteValuationRing p hp
  exact ⟨modularLevelwiseExtension_smooth p hp hp5,
    modularFull_extensionProperty_smooth p hp hp5,
    normalFlatGenericClopenExtension_smoothTestClass_unconditional
      ((basePrime p hp).localRing)⟩

end ModularGL2

/-! ## 4. Siegel / SHS pullback extension packaging -/

/-- **Siegel / SHS pullback extension theorem.** -/
theorem shs_pullback_extension_of_transfer
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {Lb : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier)
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.targetDatum) D.targetPrime))
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hbase : HasAllLevelCoverWithEP D.baseGenericShimuraVariety.testClass
      D.baseModel.structureMorphism) :
    HasAllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
      (D.targetNormalizationModel g).structureMorphism :=
  D.targetNormalizationModel_hasAllLevelCoverWithEP g hT hrestrict hbase

end HealthySmoothExtension
end VasiuICM

#print axioms VasiuICM.HealthySmoothExtension.normalFlatGenericClopenExtension_smoothTestClass_unconditional
#print axioms VasiuICM.HealthySmoothExtension.smooth_over_dvr_isNormalScheme
#print axioms VasiuICM.HealthySmoothExtension.healthyRegularTestClass_of_route9A
#print axioms VasiuICM.HealthySmoothExtension.hasExtensionProperty_smooth_of_route9A
#print axioms VasiuICM.HealthySmoothExtension.route9B_implies_smooth_extension
#print axioms VasiuICM.HealthySmoothExtension.gl2_smooth_extension_unconditional
#print axioms VasiuICM.HealthySmoothExtension.shs_pullback_extension_of_transfer
