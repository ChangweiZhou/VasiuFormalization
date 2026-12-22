import RequestProject.Vasiu.PolynomialSegreOverlapCoordinates
import RequestProject.Vasiu.PolynomialSegreProductChartCover
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceStructure
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal product charts, with their actual structural scalar maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra polynomialAwayCoefficientAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

abbrev polynomialCoordinateDoubleChartInclusion (i i' : σ) :=
  Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i')
    ((MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R i'))
    (by decide : 0 < (1+1:ℕ))

theorem polynomialCoordinateDoubleChartInclusion_structure (i i' : σ) :
    polynomialCoordinateDoubleChartInclusion (R := R) i i' ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R =
      Spec.map (CommRingCat.ofHom (algebraMap R
        (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i')))) := by
  rw [FiniteCoordinate.polynomialProjectiveSpaceToSpec,← Category.assoc,Proj.awayι_toSpecZero,
    ← Spec.map_comp]
  rfl

/-- The product chart is the Spec of the tensor of the two original Away rings,
not an independently chosen affine presentation. -/
def polynomialSegreDoubleProductChart (i i' : σ) (j j' : τ) :
    Spec (.of (PolynomialSegreOverlapTensor (R := R) i i' j j')) ⟶
      pullback (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R) (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) :=
  (pullbackSpecIso R
    (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i'))
    (Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j'))).inv ≫
  pullback.map _ _ _ _ (polynomialCoordinateDoubleChartInclusion (R := R) i i')
    (polynomialCoordinateDoubleChartInclusion (R := R) j j') (𝟙 _)
    (by simpa only [Category.comp_id] using! (polynomialCoordinateDoubleChartInclusion_structure (R := R) i i').symm)
    (by simpa only [Category.comp_id] using! (polynomialCoordinateDoubleChartInclusion_structure (R := R) j j').symm)

@[reassoc] theorem polynomialSegreDoubleProductChart_fst (i i' : σ) (j j' : τ) :
    polynomialSegreDoubleProductChart (R := R) i i' j j' ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') →+*
          PolynomialSegreOverlapTensor (R := R) i i' j j')) ≫ polynomialCoordinateDoubleChartInclusion (R := R) i i' := by
  simp only [polynomialSegreDoubleProductChart,Category.assoc,pullback.map,pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc]

@[reassoc] theorem polynomialSegreDoubleProductChart_snd (i i' : σ) (j j' : τ) :
    polynomialSegreDoubleProductChart (R := R) i i' j j' ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j') →ₐ[R]
          PolynomialSegreOverlapTensor (R := R) i i' j j').toRingHom) ≫
            polynomialCoordinateDoubleChartInclusion (R := R) j j' := by
  simp only [polynomialSegreDoubleProductChart,Category.assoc,pullback.map,pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rfl

instance polynomialSegreDoubleProductChart_isOpenImmersion (i i' : σ) (j j' : τ) :
    IsOpenImmersion (polynomialSegreDoubleProductChart (R := R) i i' j j') := by
  unfold polynomialSegreDoubleProductChart
  infer_instance

theorem polynomialSegreDoubleProductChart_opensRange (i i' : σ) (j j' : τ) :
    (polynomialSegreDoubleProductChart (R := R) i i' j j').opensRange =
      (pullback.fst (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') ⊓
      (pullback.snd (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j') := by
  dsimp only [polynomialSegreDoubleProductChart]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  have hi : Set.range (polynomialCoordinateDoubleChartInclusion (R := R) i i') =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i * MvPolynomial.X i') : Set _) :=
    congrArg SetLike.coe (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X i * MvPolynomial.X i')
      ((MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R i'))
      (by decide : 0 < (1+1:ℕ)))
  have hj : Set.range (polynomialCoordinateDoubleChartInclusion (R := R) j j') =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j * MvPolynomial.X j') : Set _) :=
    congrArg SetLike.coe (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule τ R)
      (MvPolynomial.X j * MvPolynomial.X j')
      ((MvPolynomial.isHomogeneous_X R j).mul (MvPolynomial.isHomogeneous_X R j'))
      (by decide : 0 < (1+1:ℕ)))
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_opensRange,Scheme.Pullback.range_map,hi,hj]
  rfl

/-- The actual scheme-theoretic intersection of the two tensor charts is
this double-Away tensor Spec; the equality of open ranges identifies
open immersions, not merely their underlying points. -/
def polynomialSegreProductChartOverlapIso (i i' : σ) (j j' : τ) :
    pullback (polynomialSegreProductChart (R := R) i j)
      (polynomialSegreProductChart (R := R) i' j') ≅
        Spec (.of (PolynomialSegreOverlapTensor (R := R) i i' j j')) :=
  IsOpenImmersion.isoOfRangeEq
    (pullback.fst _ _ ≫ polynomialSegreProductChart (R := R) i j)
    (polynomialSegreDoubleProductChart (R := R) i i' j j') (by
      rw [IsOpenImmersion.range_pullback_to_base_of_left]
      change ((polynomialSegreProductChart (R := R) i j).opensRange ⊓
        (polynomialSegreProductChart (R := R) i' j').opensRange).1 =
          (polynomialSegreDoubleProductChart (R := R) i i' j j').opensRange.1
      rw [polynomialSegreProductChart_opensRange,polynomialSegreProductChart_opensRange,
        polynomialSegreDoubleProductChart_opensRange]
      simp only [Proj.basicOpen_mul,Scheme.Hom.preimage_inf]
      exact congrArg (fun U : (pullback
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)).Opens => U.1)
          (inf_inf_inf_comm _ _ _ _))

@[reassoc] theorem polynomialSegreProductChartOverlapIso_hom_chart (i i' : σ) (j j' : τ) :
    (polynomialSegreProductChartOverlapIso (R := R) i i' j j').hom ≫
      polynomialSegreDoubleProductChart (R := R) i i' j j' =
        pullback.fst _ _ ≫ polynomialSegreProductChart (R := R) i j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end VasiuICM
#print axioms VasiuICM.polynomialSegreDoubleProductChart_fst
#print axioms VasiuICM.polynomialSegreDoubleProductChart_snd
#print axioms VasiuICM.polynomialSegreDoubleProductChart_isOpenImmersion

#print axioms VasiuICM.polynomialSegreProductChartOverlapIso
#print axioms VasiuICM.polynomialSegreProductChartOverlapIso_hom_chart
