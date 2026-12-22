import RequestProject.Vasiu.PolynomialSegreChartMap
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceStructure
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal product charts, with their actual structural scalar maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

abbrev polynomialCoordinateChartInclusion (i : σ) :=
  Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) one_pos

theorem polynomialCoordinateChartInclusion_structure (i : σ) :
    polynomialCoordinateChartInclusion (R := R) i ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateAwayConstants (R := R) i)) :=
  FiniteCoordinate.polynomialProjectiveSpace_chart_structure σ R i

/-- The product chart is the Spec of the tensor of the two original Away rings,
not an independently chosen affine presentation. -/
def polynomialSegreProductChart (i : σ) (j : τ) :
    Spec (.of (PolynomialSegreChartTensor (R := R) i j)) ⟶
      pullback (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R) (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) :=
  (pullbackSpecIso R
    (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    (Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j))).inv ≫
  pullback.map _ _ _ _ (polynomialCoordinateChartInclusion (R := R) i)
    (polynomialCoordinateChartInclusion (R := R) j) (𝟙 _)
    (by simpa only [Category.comp_id] using! (polynomialCoordinateChartInclusion_structure (R := R) i).symm)
    (by simpa only [Category.comp_id] using! (polynomialCoordinateChartInclusion_structure (R := R) j).symm)

@[reassoc] theorem polynomialSegreProductChart_fst (i : σ) (j : τ) :
    polynomialSegreProductChart (R := R) i j ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) →+*
          PolynomialSegreChartTensor (R := R) i j)) ≫ polynomialCoordinateChartInclusion (R := R) i := by
  simp only [polynomialSegreProductChart,Category.assoc,pullback.map,pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc]

@[reassoc] theorem polynomialSegreProductChart_snd (i : σ) (j : τ) :
    polynomialSegreProductChart (R := R) i j ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j) →ₐ[R]
          PolynomialSegreChartTensor (R := R) i j).toRingHom) ≫
            polynomialCoordinateChartInclusion (R := R) j := by
  simp only [polynomialSegreProductChart,Category.assoc,pullback.map,pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rfl

instance polynomialSegreProductChart_isOpenImmersion (i : σ) (j : τ) :
    IsOpenImmersion (polynomialSegreProductChart (R := R) i j) := by
  unfold polynomialSegreProductChart
  infer_instance

end VasiuICM
#print axioms VasiuICM.polynomialSegreProductChart_fst
#print axioms VasiuICM.polynomialSegreProductChart_snd
#print axioms VasiuICM.polynomialSegreProductChart_isOpenImmersion
