import RequestProject.Vasiu.PolynomialSegreChartAgreement
import RequestProject.Vasiu.PolynomialSegreOverlapProjections
import Mathlib.AlgebraicGeometry.Gluing

/-! The actual Segre morphism, glued from literal tensor charts using the
produced scheme-theoretic overlap isomorphism and exact restriction maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable (σ τ : Type) (R : Type u) [CommRing R]

abbrev PolynomialProjectiveProduct :=
  pullback (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
    (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)

def polynomialSegreSourceAffineCover :
    (PolynomialProjectiveProduct σ τ R).AffineOpenCover where
  I₀ := σ × τ
  X ij := .of (PolynomialSegreChartTensor (R := R) ij.1 ij.2)
  f ij := polynomialSegreProductChart (R := R) ij.1 ij.2
  idx x := (TopologicalSpace.Opens.mem_iSup.mp
    ((polynomialSegreProductChart_cover (R := R) σ τ).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (polynomialSegreProductChart (R := R) _ _).opensRange
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((polynomialSegreProductChart_cover (R := R) σ τ).ge (Set.mem_univ x))).choose_spec

theorem polynomialSegreChartToProj_pullback_compatible (ij kl : σ × τ) :
    pullback.fst (polynomialSegreProductChart (R := R) ij.1 ij.2)
        (polynomialSegreProductChart (R := R) kl.1 kl.2) ≫
      polynomialSegreChartToProj (R := R) ij.1 ij.2 =
    pullback.snd (polynomialSegreProductChart (R := R) ij.1 ij.2)
        (polynomialSegreProductChart (R := R) kl.1 kl.2) ≫
      polynomialSegreChartToProj (R := R) kl.1 kl.2 := by
  rw [← polynomialSegreProductChartOverlapIso_hom_fst (R := R) ij.1 kl.1 ij.2 kl.2,
    ← polynomialSegreProductChartOverlapIso_hom_snd (R := R) ij.1 kl.1 ij.2 kl.2,
    Category.assoc,Category.assoc,polynomialSegreChartToProj_overlap]

def polynomialSegre : PolynomialProjectiveProduct σ τ R ⟶
    Proj (MvPolynomial.homogeneousSubmodule (σ × τ) R) :=
  (polynomialSegreSourceAffineCover σ τ R).openCover.glueMorphisms
    (fun ij => polynomialSegreChartToProj (R := R) ij.1 ij.2)
    (polynomialSegreChartToProj_pullback_compatible σ τ R)

@[reassoc] theorem polynomialSegre_chart (i : σ) (j : τ) :
    polynomialSegreProductChart (R := R) i j ≫ polynomialSegre σ τ R =
      polynomialSegreChartToProj (R := R) i j :=
  (polynomialSegreSourceAffineCover σ τ R).openCover.ι_glueMorphisms _ _ (i,j)

end VasiuICM
#print axioms VasiuICM.polynomialSegre
#print axioms VasiuICM.polynomialSegre_chart
