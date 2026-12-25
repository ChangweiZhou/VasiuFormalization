import RequestProject.Vasiu.AwayOriginalFullArithmeticTower
import RequestProject.Vasiu.AwayOriginalFullCompactOpenLimit
import RequestProject.Vasiu.OriginalPrescribedDrinfeldLimitFlatSurjective
import RequestProject.Vasiu.OriginalCoefficientArithmeticSurjective
import RequestProject.Vasiu.ModularPrimeBaseResidueCharacteristic
import RequestProject.Conditional.FullPrimeToPFromFiniteQuotient
import RequestProject.Vasiu.TargetMSourceFaithful

/-!
# The modular `GL₂(𝔸_f^p)` full prime-to-`p` tower as a `FullPrimeToPICM`

For a prime `p ≥ 5`, with `R = (basePrime p hp).localRing` (the localization of
`ℤ` at `p`) and `Γ = GL₂(𝔸_f^p)` (the represented away-from-`p` points with their
existing topology), this module wires the already constructed modular tower into
the source-facing structure `FullHeckeICM.FullPrimeToPICM Γ R T`, through the
constructor `FullPrimeToPICM.ofFiniteQuotientComparison`.

## What is proved here (from existing modular constructions)

* `modularFullStructure`: the actual structure morphism of the original prescribed
  Drinfeld inverse limit `𝓜 ⟶ Spec R`; it is literally the structure morphism
  of the action `awayOriginalRepresentedLimitAction`.
* `modularFullStructure_surjective`: surjectivity of `𝓜 ⟶ Spec R`, from
  surjectivity of the limit base map (`originalPrescribedDrinfeldLimitBase_surjective`)
  and of the level-three coefficient scheme over `Spec R`
  (`originalCoefficient_arithmetic_surjective`, using `3 ∈ R^×` for `p ≥ 5`).
* `modularFullBaseQuotient_surjective`: the actual base-level (principal level 3)
  quotient is surjective over `Spec R` (this is the finite comparison fed to the
  constructor, with the identity isomorphism).
* `modularFullTower_isLimitOfLevels`: the limit clause over all compact open
  levels, from `awayOriginalFullCompactOpen_isLimitOfLevels`.
* `modularFullPrimeToPICM T hext`: the full `FullPrimeToPICM`.  Its fields
  `model_surjective`, `model_flat`, `action`, `levels`, `baseLevel`,
  `isSmoothTower`, `isProEtaleAtBaseLevel` and `isLimitOfLevels` are all
  produced from the modular constructions (flatness and the pro-étale clause are
  derived inside `ofFiniteQuotientComparison` from the smooth tower and the limit
  clause).

## Explicit hypotheses of this module

1. `ModularLevelwiseExtension p hp hp5 T` — the level-wise healthy-regular
   extension clause for the modular tower at full prime-to-`p` level (classically:
   good reduction of elliptic curves with full prime-to-`p` level structure over
   healthy regular test schemes).  This is the argument `hext` of
   `modularFullPrimeToPICM`.  It is proved in later modules: for all smooth test
   schemes in `ModularLevelwiseExtensionSmooth`, and for every class of locally
   noetherian flat normal test schemes in `ModularLevelwiseExtensionNormal`. Note that the
   extension property of a *single* finite modular level is false
   (`StandardModularLevelThreeNoExtensionProperty`), so it cannot be obtained
   from a finite level alone.
2. OPEN: for the endpoint `modular_targetMSpine_sourceFaithful`: an actual generic
   scheme `V ⟶ Spec K` with an isomorphism `genericIso` from the generic fibre of
   the modular full model, over `Spec K`, an action `genericAction` of `Γ` on `V`
   over `Spec K`, and the equivariance `genericIso_equivariant`.  These are the
   generic identification with the actual Shimura variety; this module does not
   construct them and does not identify `V` with any Shimura variety.

No other hypothesis is used.  The test class `T` is arbitrary.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance modularFullTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance modularFullTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

/-- The actual structure morphism `𝓜 ⟶ Spec R` of the original prescribed
Drinfeld inverse limit over the modular base ring. -/
def modularFullStructure :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      baseScheme ((basePrime p hp).localRing) :=
  originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
      (CoordinateRing ((basePrime p hp).localRing))))

include hp5 in
/-- The modular full structure morphism is surjective. -/
theorem modularFullStructure_surjective : Surjective (modularFullStructure p hp) := by
  have h3 : IsUnit (3 : (basePrime p hp).localRing) := by
    have := modularBase_natCast_isUnit p hp 3 (by omega) (by omega)
    exact_mod_cast this
  letI : Surjective (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing)) :=
    originalPrescribedDrinfeldLimitBase_surjective _
  letI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
      (CoordinateRing ((basePrime p hp).localRing))))) :=
    originalCoefficient_arithmetic_surjective _ h3
  unfold modularFullStructure
  infer_instance

/-- The represented limit action is an action over `modularFullStructure`. -/
def modularFullAction :
    HeckeAction (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (modularFullStructure p hp) :=
  awayOriginalRepresentedLimitAction p hp hp5

/-- The actual compact-open quotient system of the modular tower. -/
def modularFullLevels : FiniteLevelSystem (modularFullAction p hp hp5) :=
  awayOriginalFullFiniteLevelSystem p hp hp5

theorem modularFullLevels_isSmoothTower :
    IsSmoothLevelTower (modularFullLevels p hp hp5) (awayOriginalFullBaseLevel p hp) :=
  awayOriginalFullFiniteLevelSystem_isSmoothTower p hp hp5

/-- The limit clause over all actual compact open levels. -/
theorem modularFullTower_isLimitOfLevels : IsLimitOfLevels (modularFullLevels p hp hp5) := by
  intro Z g hg
  exact awayOriginalFullCompactOpen_isLimitOfLevels p hp hp5 g
    (fun {_ _} h => hg h)

/-- The actual base-level quotient is surjective over `Spec R` (since the full
structure morphism factors through it and is surjective). -/
theorem modularFullBaseQuotient_surjective :
    Surjective ((modularFullLevels p hp hp5) (awayOriginalFullBaseLevel p hp)).structMor := by
  let L := (modularFullLevels p hp hp5) (awayOriginalFullBaseLevel p hp)
  haveI : Surjective (L.proj ≫ L.structMor) := by
    rw [L.proj_structMor]; exact modularFullStructure_surjective p hp hp5
  exact Surjective.of_comp (f := L.proj) _

/-- **The open level-wise extension clause for the modular tower** (the field
`levelwiseExtension` of `FullPrimeToPICM`, stated for the modular tower and the
test class `T`).  For an arbitrary `T` this is a hypothesis; see
`modularLevelwiseExtension_of_normal` and `modularLevelwiseExtension_smooth` for the
classes where it is a theorem. -/
def ModularLevelwiseExtension (T : HealthyRegularTestClass ((basePrime p hp).localRing)) :
    Prop :=
  ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
    T.IsHealthyRegular fY →
    ∀ u : genericFibre fY ⟶ genericFibre (modularFullStructure p hp),
      u ≫ genericFibreStruct (modularFullStructure p hp) = genericFibreStruct fY →
      ∀ H' : CompactOpenSubgroup
          (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)),
        ∃! v : {v : Y ⟶ ((modularFullLevels p hp hp5) H').Q //
            v ≫ ((modularFullLevels p hp hp5) H').structMor = fY},
          genericFibreMap v.1 v.2 =
            u ≫ genericFibreMap ((modularFullLevels p hp hp5) H').proj
              ((modularFullLevels p hp hp5) H').proj_structMor

/-- **The modular full prime-to-`p` integral model**, assembled by
`ofFiniteQuotientComparison` from the actual modular tower.  The only input is
the open level-wise extension clause `hext`. -/
def modularFullPrimeToPICM (T : HealthyRegularTestClass ((basePrime p hp).localRing))
    (hext : ModularLevelwiseExtension p hp hp5 T) :
    FullPrimeToPICM (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      ((basePrime p hp).localRing) T :=
  FullPrimeToPICM.ofFiniteQuotientComparison (modularFullStructure p hp)
    (modularFullAction p hp hp5) (modularFullLevels p hp hp5)
    (awayOriginalFullBaseLevel p hp) (modularFullLevels_isSmoothTower p hp hp5)
    (modularFullTower_isLimitOfLevels p hp hp5) (H := awayOriginalFullBaseLevel p hp) le_rfl
    _ (Iso.refl _) (Category.id_comp _) (modularFullBaseQuotient_surjective p hp hp5) hext

section
variable (T : HealthyRegularTestClass ((basePrime p hp).localRing))
  (hext : ModularLevelwiseExtension p hp hp5 T)

@[simp] theorem modularFullPrimeToPICM_model :
    (modularFullPrimeToPICM p hp hp5 T hext).model =
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) := rfl
@[simp] theorem modularFullPrimeToPICM_modelStructure :
    (modularFullPrimeToPICM p hp hp5 T hext).modelStructure = modularFullStructure p hp := rfl
@[simp] theorem modularFullPrimeToPICM_levels :
    (modularFullPrimeToPICM p hp hp5 T hext).levels = awayOriginalFullFiniteLevelSystem p hp hp5 :=
  rfl
@[simp] theorem modularFullPrimeToPICM_baseLevel :
    (modularFullPrimeToPICM p hp hp5 T hext).baseLevel = awayOriginalFullBaseLevel p hp := rfl

include hp5 hext in
/-- The extension property of the full modular model, conditional only on the
open level-wise extension clause. -/
theorem modularFull_extensionProperty :
    HasExtensionProperty T (modularFullStructure p hp) :=
  (modularFullPrimeToPICM p hp hp5 T hext).model_extensionProperty

/-- **Endpoint for the modular tower.**  `TargetMConclusionSourceFaithful` for the
actual modular `GL₂(𝔸_f^p)` tower, from exactly the open hypotheses:
the level-wise extension clause `hext`, and the generic identification
(`genericIso`, `genericIso_over`, `genericAction`, `genericIso_equivariant`)
with an independently given generic scheme `V`. -/
theorem modular_targetMSpine_sourceFaithful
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
      ({ fullTower := modularFullPrimeToPICM p hp hp5 T hext
         genericIso := genericIso
         genericIso_over := genericIso_over
         genericAction := genericAction
         genericIso_equivariant := genericIso_equivariant } :
        TargetMSourceFaithfulInput
          (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
          ((basePrime p hp).localRing) T V v) :=
  targetMSpine_sourceFaithful _

end

end VasiuICM
#print axioms VasiuICM.modularFullStructure_surjective
#print axioms VasiuICM.modularFullTower_isLimitOfLevels
#print axioms VasiuICM.modularFullBaseQuotient_surjective
#print axioms VasiuICM.modularFullPrimeToPICM
#print axioms VasiuICM.modularFull_extensionProperty
#print axioms VasiuICM.modular_targetMSpine_sourceFaithful
