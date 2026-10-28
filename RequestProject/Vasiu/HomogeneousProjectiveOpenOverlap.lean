import RequestProject.Vasiu.HomogeneousCubicOverlapIdeals
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

def homogeneousCoordinateBasicOpenIso (R : Type u) [CommRing R] (i : Fin 3) :
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X i)).toScheme ≅
      Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i))) :=
  Proj.basicOpenIsoSpec _ _ (MvPolynomial.isHomogeneous_X R i) (by decide : 0 < (1 : ℕ))

def homogeneousCoordinateOverlapToLeft (R : Type u) [CommRing R] (i j : Fin 3) :
    Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j))) ⟶
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)).toScheme :=
  Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapLeft (R := R) i j)) ≫
    (homogeneousCoordinateBasicOpenIso R i).inv

def homogeneousCoordinateOverlapToRight (R : Type u) [CommRing R] (i j : Fin 3) :
    Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      ((MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j))) ⟶
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).toScheme :=
  Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapRight (R := R) i j)) ≫
    (homogeneousCoordinateBasicOpenIso R j).inv

/-- The literal product-localization Spec is a genuine pullback of the TWO
ACTUAL projective open subschemes. Both projection readbacks are retained. -/
theorem homogeneousCoordinateOpenOverlap_isPullback
    (R : Type u) [CommRing R] (i j : Fin 3) :
    IsPullback (homogeneousCoordinateOverlapToLeft R i j)
      (homogeneousCoordinateOverlapToRight R i j)
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i)).ι
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) R
  let hi := MvPolynomial.isHomogeneous_X R i
  let hj := MvPolynomial.isHomogeneous_X R j
  let e := Proj.pullbackAwayιIso 𝒜 hi (by decide : 0 < (1 : ℕ))
    hj (by decide : 0 < (1 : ℕ))
    (rfl : (MvPolynomial.X i : MvPolynomial (Fin 3) R) * MvPolynomial.X j =
      MvPolynomial.X i * MvPolynomial.X j)
  refine (IsPullback.of_hasPullback
    (Proj.awayι 𝒜 (MvPolynomial.X i) hi (by decide : 0 < (1 : ℕ)))
    (Proj.awayι 𝒜 (MvPolynomial.X j) hj (by decide : 0 < (1 : ℕ)))).of_iso e
    (homogeneousCoordinateBasicOpenIso R i).symm
    (homogeneousCoordinateBasicOpenIso R j).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · change pullback.fst _ _ ≫ (homogeneousCoordinateBasicOpenIso R i).inv =
      e.hom ≫ (Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapLeft (R := R) i j)) ≫
        (homogeneousCoordinateBasicOpenIso R i).inv)
    dsimp only [e,homogeneousCoordinateOverlapLeft]
    rw [← Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left]
  · change pullback.snd _ _ ≫ (homogeneousCoordinateBasicOpenIso R j).inv =
      e.hom ≫ (Spec.map (CommRingCat.ofHom (homogeneousCoordinateOverlapRight (R := R) i j)) ≫
        (homogeneousCoordinateBasicOpenIso R j).inv)
    dsimp only [e,homogeneousCoordinateOverlapRight]
    rw [← Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right]
  · simp only [Iso.refl_hom,Category.comp_id]
    rfl
  · simp only [Iso.refl_hom,Category.comp_id]
    rfl

/-- Restriction along an actual scheme isomorphism detects equality of ideal
sheaves; useful for transporting common-chart calculations to the pullback. -/
theorem idealSheaf_comap_injective_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Function.Injective (fun I : Y.IdealSheafData => I.comap e.hom) := by
  intro I J h
  have hh := congrArg (fun K : X.IdealSheafData => K.comap e.inv) h
  simpa only [← Scheme.IdealSheafData.comap_comp,Iso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] using hh

end VasiuICM
#print axioms VasiuICM.homogeneousCoordinateOpenOverlap_isPullback
#print axioms VasiuICM.idealSheaf_comap_injective_of_iso
