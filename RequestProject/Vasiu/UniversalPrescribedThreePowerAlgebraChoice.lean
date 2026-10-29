import RequestProject.Vasiu.UniversalThreePowerPrescribedRefinement

/-! Selected ACTUAL prescribed-level-three refinements. The stored laws come
from the constructed closed cut. The coefficient-ring algebra is the literal
composite through the original higher-basis algebra, and finiteness follows
by transitivity. Nonemptiness and flatness are not fields or conclusions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

structure PrescribedThreePowerAlgebra (r : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra (threePowerBasisAlgebra R r).carrier carrier]
  [finite : Module.Finite (threePowerBasisAlgebra R r).carrier carrier]
  specification :
    let C := threePowerBasisAlgebra R r
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
    let k := Spec.map (CommRingCat.ofHom (algebraMap C.carrier carrier))
    let PD := schemeHomOverComp k rfl C.first
    let QD := schemeHomOverComp k rfl C.second
    G.IsDrinfeldBasisOver (3^(r+1)) (k ≫ t) PD QD ∧
    (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (3^r) PD).val =
      (k ≫ t) ≫ (universalIntrinsicFirst R).val ∧
    (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (3^r) QD).val =
      (k ≫ t) ≫ (universalIntrinsicSecond R).val ∧
    ∀ (Z : Scheme) (u : Z ⟶ Spec (CommRingCat.of C.carrier)),
      (u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first).val =
        (u ≫ t) ≫ (universalIntrinsicFirst R).val ∧
       u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second).val =
        (u ≫ t) ≫ (universalIntrinsicSecond R).val) ↔
      ∃! l : Z ⟶ Spec (CommRingCat.of carrier), l ≫ k = u

attribute [instance] PrescribedThreePowerAlgebra.ring PrescribedThreePowerAlgebra.algebra
  PrescribedThreePowerAlgebra.finite

def prescribedThreePowerAlgebra (r : ℕ) : PrescribedThreePowerAlgebra R r :=
  Classical.choice (by
    obtain ⟨D,hD,hA,hfin,hb,hP,hQ,hrep⟩ := exists_prescribedThreePower_refinement R r
    exact ⟨{
      carrier := D
      ring := hD
      algebra := hA
      finite := hfin
      specification := ⟨hb,hP,hQ,hrep⟩
    }⟩)

namespace PrescribedThreePowerAlgebra
variable {R} {r : ℕ} (D : PrescribedThreePowerAlgebra R r)

def coefficientRingHom : CoordinateRing R →+* D.carrier :=
  (algebraMap (threePowerBasisAlgebra R r).carrier D.carrier).comp
    (algebraMap (CoordinateRing R) (threePowerBasisAlgebra R r).carrier)

instance coefficientAlgebra : Algebra (CoordinateRing R) D.carrier := D.coefficientRingHom.toAlgebra

instance coefficientScalarTower : IsScalarTower (CoordinateRing R)
    (threePowerBasisAlgebra R r).carrier D.carrier :=
  IsScalarTower.of_algebraMap_eq (R := CoordinateRing R)
    (S := (threePowerBasisAlgebra R r).carrier) (A := D.carrier) (fun _ => rfl)

instance coefficientFinite : Module.Finite (CoordinateRing R) D.carrier :=
  Module.Finite.trans (threePowerBasisAlgebra R r).carrier D.carrier

def cutMap : Spec (CommRingCat.of D.carrier) ⟶
    Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) :=
  Spec.map (CommRingCat.ofHom (algebraMap (threePowerBasisAlgebra R r).carrier D.carrier))

def baseMap : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  D.cutMap ≫ Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (threePowerBasisAlgebra R r).carrier))

theorem baseMap_eq_spec : D.baseMap =
    Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap (threePowerBasisAlgebra R r).carrier D.carrier)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisAlgebra R r).carrier)) =
    Spec.map ((CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisAlgebra R r).carrier)) ≫
      (CommRingCat.ofHom (algebraMap (threePowerBasisAlgebra R r).carrier D.carrier)))
  exact (Spec.map_comp _ _).symm

def first : SchemeHomOver D.baseMap (universalAbelianScheme R).hom :=
  schemeHomOverComp D.cutMap rfl (threePowerBasisAlgebra R r).first

def second : SchemeHomOver D.baseMap (universalAbelianScheme R).hom :=
  schemeHomOverComp D.cutMap rfl (threePowerBasisAlgebra R r).second

theorem basis : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
    (3^(r+1)) D.baseMap D.first D.second := D.specification.1

theorem first_lower :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      D.baseMap (3^r) D.first).val = D.baseMap ≫ (universalIntrinsicFirst R).val :=
  D.specification.2.1

theorem second_lower :
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      D.baseMap (3^r) D.second).val = D.baseMap ≫ (universalIntrinsicSecond R).val :=
  D.specification.2.2.1

theorem lifting_iff (Z : Scheme)
    (u : Z ⟶ Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier)) :
    (u ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) (threePowerBasisAlgebra R r).first).val =
      (u ≫ Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (threePowerBasisAlgebra R r).carrier))) ≫ (universalIntrinsicFirst R).val ∧
     u ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) (threePowerBasisAlgebra R r).second).val =
      (u ≫ Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (threePowerBasisAlgebra R r).carrier))) ≫ (universalIntrinsicSecond R).val) ↔
    ∃! l : Z ⟶ Spec (CommRingCat.of D.carrier), l ≫ D.cutMap = u :=
  D.specification.2.2.2 Z u

end PrescribedThreePowerAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerAlgebra
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.coefficientFinite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.first_lower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.lifting_iff
