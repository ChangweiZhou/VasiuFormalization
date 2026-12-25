import RequestProject.Vasiu.ModularFullPrimeToPICM
import RequestProject.Vasiu.AwayOriginalFullDVRPointExtension
import RequestProject.Vasiu.AwayOriginalFullCompactOpenGeometry
import RequestProject.Conditional.AffineModelDVRExtension

/-!
# The level-wise extension clause of the modular tower, for normal test schemes

`ModularLevelwiseExtension p hp hp5 T` was the first of the two open inputs of
`modular_targetMSpine_sourceFaithful`. This file proves it for every test class `T` whose members
are locally noetherian, flat over the base, and normal (all local rings are integrally closed
domains): `modularLevelwiseExtension_of_normal`.

The proof: the full modular model is affine and has the point extension property for discrete
valuation rings (`awayOriginalFull_existsUnique_DVR_extension`), so
`ICMGeometry.exists_extension_of_dvrPointExtension` extends the given map on the generic fibre to a
map into the full model; the projection to a finite level gives existence there. Uniqueness is
separatedness of the finite level and density of the generic fibre of a flat scheme.

The generic datum is a map into the generic fibre of the **full** model. The false extension
property of a single finite level (`StandardModularLevelThreeNoExtensionProperty`) is not used and
not claimed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry FiniteLevel FullHeckeICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance normalExtensionTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance normalExtensionTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

include hp5 in
/-- The full modular model has the point extension property for discrete valuation rings. -/
theorem modularFullStructure_hasDVRPointExtension :
    HasDVRPointExtension (modularFullStructure p hp) := by
  intro R K _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨s, hs, -⟩ := awayOriginalFull_existsUnique_DVR_extension p hp hp5 R K h hh
  exact ⟨s, hs⟩

/-- **The level-wise extension clause of the modular tower**, for every test class of locally
noetherian flat normal schemes. -/
theorem modularLevelwiseExtension_of_normal
    (T : HealthyRegularTestClass ((basePrime p hp).localRing))
    (hnoeth : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
      T.IsHealthyRegular fY → IsLocallyNoetherian Y)
    (hflat : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
      T.IsHealthyRegular fY → Flat fY)
    (hnormal : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme ((basePrime p hp).localRing)),
      T.IsHealthyRegular fY → ∀ y : Y,
        IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)) :
    ModularLevelwiseExtension p hp hp5 T := by
  intro Y fY hY u hu H'
  have := hnoeth fY hY
  have := hflat fY hY
  have : IsAffine (originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)) :=
    inferInstanceAs (IsAffine (Spec _))
  have : IsSeparated ((modularFullLevels p hp hp5) H').structMor :=
    (awayOriginalFullCompactOpenQuotient_geometry p hp hp5 H').2.1
  obtain ⟨v, hv₁, hv₂⟩ := exists_extension_of_dvrPointExtension (modularFullStructure p hp)
    (modularFullStructure_hasDVRPointExtension p hp hp5) fY (hnormal fY hY)
    (u ≫ genericFibreProj (modularFullStructure p hp))
    (by rw [Category.assoc, genericFibre_condition, ← Category.assoc, hu, ← genericFibre_condition])
  have hvu : genericFibreMap v hv₁ = u := by
    apply genericFibre_hom_ext
    · rw [genericFibreMap_proj, hv₂]
    · rw [genericFibreMap_struct, hu]
  let L := (modularFullLevels p hp hp5) H'
  have hw : (v ≫ L.proj) ≫ L.structMor = fY := by
    rw [Category.assoc, L.proj_structMor, hv₁]
  have hwu : genericFibreMap (v ≫ L.proj) hw = u ≫ genericFibreMap L.proj L.proj_structMor := by
    rw [genericFibreMap_comp v hv₁ L.proj L.proj_structMor, hvu]
  refine ⟨⟨v ≫ L.proj, hw⟩, hwu, ?_⟩
  rintro ⟨w, hw'⟩ hwu'
  exact Subtype.ext (GenericDominance.hom_ext_over_base_of_flat hw' hw (hwu'.trans hwu.symm))

end VasiuICM
#print axioms VasiuICM.modularFullStructure_hasDVRPointExtension
#print axioms VasiuICM.modularLevelwiseExtension_of_normal
