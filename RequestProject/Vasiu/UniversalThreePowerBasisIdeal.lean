import RequestProject.Vasiu.NativeTorsionPairBasisFiniteEtale
import RequestProject.Vasiu.UniversalThreePowerBasisPairMap

/-! The actual finite étale basis cut for the original universal family. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

 theorem threePowerLevel_isUnit (r : ℕ) : IsUnit ((3^(r+1):ℕ):CoordinateRing R) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using! (coordinateThree_isUnit R).pow (r+1)

local instance (r : ℕ) : IsFinite
    (((universalAbelianScheme R).toCommGroupSchemeOver).torsion (3^(r+1))).hom :=
  universalAbelianScheme_torsion_isFinite R _ (threePowerLevel_isUnit R r)
local instance (r : ℕ) : Etale
    (((universalAbelianScheme R).toCommGroupSchemeOver).torsion (3^(r+1))).hom :=
  universalAbelianScheme_torsion_etale R _ (threePowerLevel_isUnit R r)
local instance : SmoothOfRelativeDimension 1 (universalAbelianScheme R).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R

def threePowerBasisIdeal (r : ℕ) :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBasisIdeal (3^(r+1))

def threePowerBasisIdealBase (r : ℕ) : (threePowerBasisIdeal R r).subscheme ⟶
    Spec (CommRingCat.of (CoordinateRing R)) :=
  (threePowerBasisIdeal R r).subschemeι ≫
    ((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBase (3^(r+1))

def threePowerBasisIdealFirst (r : ℕ) :
    SchemeHomOver (threePowerBasisIdealBase R r) (universalAbelianScheme R).hom :=
  schemeHomOverComp (threePowerBasisIdeal R r).subschemeι rfl
    (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairFirst (3^(r+1)))

def threePowerBasisIdealSecond (r : ℕ) :
    SchemeHomOver (threePowerBasisIdealBase R r) (universalAbelianScheme R).hom :=
  schemeHomOverComp (threePowerBasisIdeal R r).subschemeι rfl
    (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairSecond (3^(r+1)))

theorem threePowerBasisIdeal_basis (r : ℕ) :
    ((universalAbelianScheme R).toCommGroupSchemeOver).IsDrinfeldBasisOver
      (3^(r+1)) (threePowerBasisIdealBase R r)
      (threePowerBasisIdealFirst R r) (threePowerBasisIdealSecond R r) := by
  apply (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBasisIdeal_comap_iff
    (3^(r+1)) (threePowerBasisIdeal R r).subschemeι).mp
  simpa only [Category.id_comp] using!
    AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot
      (threePowerBasisIdeal R r) (𝟙 _)

theorem threePowerBasisIdeal_finiteEtale (r : ℕ) :
    IsFinite (threePowerBasisIdealBase R r) ∧ Etale (threePowerBasisIdealBase R r) :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBasisIdeal_finiteEtale (3^(r+1))

theorem threePowerBasisIdeal_pairMap_comap (r : ℕ) :
    (threePowerBasisIdeal R r).comap (threePowerBasisPairMap R r) = ⊥ := by
  apply (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBasisIdeal_comap_iff
    (3^(r+1)) (threePowerBasisPairMap R r)).mpr
  exact (AnthropicBasisRepresentationAux.isDrinfeldBasisOver_congr
    ((universalAbelianScheme R).toCommGroupSchemeOver).toAnthropicRelativeGroupLaw
    (3^(r+1)) (threePowerBasisPairMap_over R r).symm
    (threePowerBasisAlgebra R r).first (threePowerBasisAlgebra R r).second
    (schemeHomOverComp (threePowerBasisPairMap R r) rfl
      (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairFirst (3^(r+1))))
    (schemeHomOverComp (threePowerBasisPairMap R r) rfl
      (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairSecond (3^(r+1))))
    (threePowerBasisPairMap_first R r).symm (threePowerBasisPairMap_second R r).symm).mp
      (threePowerBasisAlgebra R r).basis

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisIdeal_basis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisIdeal_finiteEtale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisIdeal_pairMap_comap
