import RequestProject.Vasiu.OriginalDrinfeldPrescribedThreeRefinement

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Selected ACTUAL prescribed-level-three refinements of the ORIGINAL chosen Drinfeld packages. The stored laws come
from the constructed closed cut. The coefficient-ring algebra is the literal
composite through the original higher-basis algebra, and finiteness follows
by transitivity. Nonemptiness and flatness are not fields or conclusions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

structure OriginalPrescribedDrinfeldAlgebra (i : UnitDrinfeldLevel R) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra (universalDrinfeldPackage R i).B₀ carrier]
  [finite : Module.Finite (universalDrinfeldPackage R i).B₀ carrier]
  specification :
    let C := (universalDrinfeldPackage R i).B₀
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))
    let k := Spec.map (CommRingCat.ofHom (algebraMap C carrier))
    let PD := schemeHomOverComp k rfl (universalDrinfeldPackage R i).univ.1.1
    let QD := schemeHomOverComp k rfl (universalDrinfeldPackage R i).univ.1.2
    G.IsDrinfeldBasisOver i.val (k ≫ t) PD QD ∧
    (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (i.val/3) PD).val =
      (k ≫ t) ≫ (universalIntrinsicFirst R).val ∧
    (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (i.val/3) QD).val =
      (k ≫ t) ≫ (universalIntrinsicSecond R).val ∧
    ∀ (Z : Scheme) (u : Z ⟶ Spec (CommRingCat.of C)),
      (u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.1).val =
        (u ≫ t) ≫ (universalIntrinsicFirst R).val ∧
       u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) (universalDrinfeldPackage R i).univ.1.2).val =
        (u ≫ t) ≫ (universalIntrinsicSecond R).val) ↔
      ∃! l : Z ⟶ Spec (CommRingCat.of carrier), l ≫ k = u

attribute [instance] OriginalPrescribedDrinfeldAlgebra.ring OriginalPrescribedDrinfeldAlgebra.algebra
  OriginalPrescribedDrinfeldAlgebra.finite

def originalPrescribedDrinfeldAlgebra (i : UnitDrinfeldLevel R) (hthree : 3 ∣ i.val) : OriginalPrescribedDrinfeldAlgebra R i :=
  Classical.choice (by
    obtain ⟨D,hD,hA,hfin,hb,hP,hQ,hrep⟩ := exists_originalDrinfeld_prescribedThree_refinement R i hthree
    exact ⟨{
      carrier := D
      ring := hD
      algebra := hA
      finite := hfin
      specification := ⟨hb,hP,hQ,hrep⟩
    }⟩)

namespace OriginalPrescribedDrinfeldAlgebra
variable {R} {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)

def coefficientRingHom : CoordinateRing R →+* D.carrier :=
  (algebraMap (universalDrinfeldPackage R i).B₀ D.carrier).comp
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀)

instance coefficientAlgebra : Algebra (CoordinateRing R) D.carrier := D.coefficientRingHom.toAlgebra

instance coefficientScalarTower : IsScalarTower (CoordinateRing R)
    (universalDrinfeldPackage R i).B₀ D.carrier :=
  IsScalarTower.of_algebraMap_eq (R := CoordinateRing R)
    (S := (universalDrinfeldPackage R i).B₀) (A := D.carrier) (fun _ => rfl)

instance coefficientFinite : Module.Finite (CoordinateRing R) D.carrier :=
  Module.Finite.trans (universalDrinfeldPackage R i).B₀ D.carrier

def cutMap : Spec (CommRingCat.of D.carrier) ⟶
    Spec (CommRingCat.of (universalDrinfeldPackage R i).B₀) :=
  Spec.map (CommRingCat.ofHom (algebraMap (universalDrinfeldPackage R i).B₀ D.carrier))

def baseMap : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  D.cutMap ≫ Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))

theorem baseMap_eq_spec : D.baseMap =
    Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap (universalDrinfeldPackage R i).B₀ D.carrier)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀)) =
    Spec.map ((CommRingCat.ofHom (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀)) ≫
      (CommRingCat.ofHom (algebraMap (universalDrinfeldPackage R i).B₀ D.carrier)))
  exact (Spec.map_comp _ _).symm

def first : SchemeHomOver D.baseMap (universalAbelianScheme R).hom :=
  schemeHomOverComp D.cutMap rfl (universalDrinfeldPackage R i).univ.1.1

def second : SchemeHomOver D.baseMap (universalAbelianScheme R).hom :=
  schemeHomOverComp D.cutMap rfl (universalDrinfeldPackage R i).univ.1.2

theorem basis : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
    i.val D.baseMap D.first D.second := D.specification.1

theorem first_lower :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      D.baseMap (i.val/3) D.first).val = D.baseMap ≫ (universalIntrinsicFirst R).val :=
  D.specification.2.1

theorem second_lower :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      D.baseMap (i.val/3) D.second).val = D.baseMap ≫ (universalIntrinsicSecond R).val :=
  D.specification.2.2.1

theorem lifting_iff (Z : Scheme)
    (u : Z ⟶ Spec (CommRingCat.of (universalDrinfeldPackage R i).B₀)) :
    (u ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (i.val/3) (universalDrinfeldPackage R i).univ.1.1).val =
      (u ≫ Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (universalDrinfeldPackage R i).B₀))) ≫ (universalIntrinsicFirst R).val ∧
     u ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (i.val/3) (universalDrinfeldPackage R i).univ.1.2).val =
      (u ≫ Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (universalDrinfeldPackage R i).B₀))) ≫ (universalIntrinsicSecond R).val) ↔
    ∃! l : Z ⟶ Spec (CommRingCat.of D.carrier), l ≫ D.cutMap = u :=
  D.specification.2.2.2 Z u

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.coefficientFinite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.first_lower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.lifting_iff
