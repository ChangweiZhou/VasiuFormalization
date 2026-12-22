import RequestProject.Vasiu.ProjectiveIdealFiniteHomogeneousGenerators
import RequestProject.Vasiu.PolynomialProjectiveOverlapLaurentRestriction

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

/-- Literal finite-coordinate chart fraction, with independent coefficient universe. -/
def finitePolynomialChartElement (n : ℕ) (F : MvPolynomial (Fin N) R)
    (hF : F.IsHomogeneous n) (i : Fin N) :
    Away (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i) :=
  Away.mk _ (MvPolynomial.isHomogeneous_X R i) n F (by simpa using! hF)

abbrev finitePolynomialProjectiveIdealChart
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData) (i : Fin N) :=
  projectiveIdealChart (MvPolynomial.homogeneousSubmodule (Fin N) R) I (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) one_pos

theorem partialLaurentDenominator_pivot (i : Fin N) (hi : i ∈ J) :
    partialLaurentDenominator N J R = (MvPolynomial.X i : MvPolynomial (Fin N) R) *
      partialLaurentDenominator N (J \ {i}) R := by
  have hsub : ({i} : Finset (Fin N)) ⊆ J := by simpa using! hi
  simpa only [partialLaurentDenominator_eq_prod,Finset.prod_singleton] using!
    partialLaurentDenominator_factor R hsub

def projectivePivotToLaurent (i : Fin N) (hi : i ∈ J) :
    Away (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i) →+*
      partialLaurentWeightComponent N J R 0 :=
  (polynomialProjectiveOverlapLaurentEquiv N J R ⟨i,hi⟩).toRingHom.comp
    ((((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
      (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_pivot N J R i hi⟩)).op).hom).comp
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i)).hom)

def projectiveIdealLaurentOverlap
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
    (hJ : J.Nonempty) : Ideal (partialLaurentWeightComponent N J R 0) :=
  (I.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R), Proj.isAffineOpen_basicOpen _ _
      (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ)⟩).map
    (polynomialProjectiveOverlapLaurentEquiv N J R hJ).toRingHom

/-- The pivot restriction carries the ORIGINAL chart ideal onto the ORIGINAL
overlap ideal in weight-zero Laurent coordinates. No ideal compatibility is
supplied: it follows from the actual ideal sheaf restriction. -/
theorem projectiveIdealPivotToLaurent_map
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
    (i : Fin N) (hi : i ∈ J) :
    (finitePolynomialProjectiveIdealChart N R I i).map (projectivePivotToLaurent N J R i hi) =
      projectiveIdealLaurentOverlap N J R I ⟨i,hi⟩ := by
  let U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).affineOpens :=
    ⟨Proj.basicOpen _ (MvPolynomial.X i),Proj.isAffineOpen_basicOpen _ _
      (MvPolynomial.isHomogeneous_X R i) one_pos⟩
  let V : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).affineOpens :=
    ⟨Proj.basicOpen _ (partialLaurentDenominator N J R),Proj.isAffineOpen_basicOpen _ _
      (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr ⟨i,hi⟩)⟩
  let ef := (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i)).hom
  let res := ((Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).presheaf.map
    (homOfLE (Proj.basicOpen_mono _ _ _ ⟨_,partialLaurentDenominator_pivot N J R i hi⟩)).op).hom
  have hef : Function.Surjective ef :=
    (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway _ _ (MvPolynomial.isHomogeneous_X R i) one_pos).hom).2
  change ((I.ideal U).comap ef).map
    ((polynomialProjectiveOverlapLaurentEquiv N J R ⟨i,hi⟩).toRingHom.comp (res.comp ef)) = _
  rw [← Ideal.map_map,← Ideal.map_map,Ideal.map_comap_of_surjective _ hef]
  have hr : (I.ideal U).map res = I.ideal V :=
    I.map_ideal (show V ≤ U from Proj.basicOpen_mono _ _ _
      ⟨_,partialLaurentDenominator_pivot N J R i hi⟩)
  rw [hr]
  rfl

/-- A SAME finite homogeneous presentation of the original chart ideal
therefore generates its actual Laurent overlap ideal by the literal
restricted homogeneous fractions. -/
theorem projectiveIdealLaurentOverlap_pivot_generators
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
    {κ : Type v} (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
    (hF : ∀ a, (F a).IsHomogeneous (d a)) (i : Fin N) (hi : i ∈ J)
    (hgen : Ideal.span (Set.range (fun a => finitePolynomialChartElement N R (d a) (F a) (hF a) i)) =
      finitePolynomialProjectiveIdealChart N R I i) :
    Ideal.span (Set.range (fun a => projectivePivotToLaurent N J R i hi
      (finitePolynomialChartElement N R (d a) (F a) (hF a) i))) =
      projectiveIdealLaurentOverlap N J R I ⟨i,hi⟩ := by
  rw [← projectiveIdealPivotToLaurent_map N J R I i hi,← hgen,Ideal.map_span,← Set.range_comp]
  rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealPivotToLaurent_map
#print axioms VasiuICM.projectiveIdealLaurentOverlap_pivot_generators
