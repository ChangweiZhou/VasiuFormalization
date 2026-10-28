import RequestProject.Vasiu.PolynomialSpecCoordinatesComparison
import RequestProject.Vasiu.PolynomialSegreOverlapTensorInstances

/-! The actual normalized Segre maps agree after restriction to the literal
four-coordinate overlap tensor. No overlap-cover identification is assumed here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra polynomialAwayCoefficientAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

def polynomialSegreChartToProj (i : σ) (j : τ) :
    Spec (.of (PolynomialSegreChartTensor (R := R) i j)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (σ × τ) R) :=
  polynomialSpecCoordinatesToProj
    (algebraMap R (PolynomialSegreChartTensor (R := R) i j))
    (polynomialSegreChartCoordinate (R := R) i j)
    (i,j) (by rw [polynomialSegreChartCoordinate_pivot (R := R)]; exact isUnit_one)

theorem polynomialSegreChartToProj_overlap (i i' : σ) (j j' : τ) :
    Spec.map (CommRingCat.ofHom (polynomialSegreOverlapLeft (R := R) i i' j j').toRingHom) ≫
        polynomialSegreChartToProj (R := R) i j =
      Spec.map (CommRingCat.ofHom (polynomialSegreOverlapRight (R := R) i i' j j').toRingHom) ≫
        polynomialSegreChartToProj (R := R) i' j' := by
  let L := polynomialSegreOverlapLeft (R := R) i i' j j'
  let Q := polynomialSegreOverlapRight (R := R) i i' j j'
  let a := fun st => Q (polynomialSegreChartCoordinate (R := R) i' j' st)
  let b := fun st => L (polynomialSegreChartCoordinate (R := R) i j st)
  have ha : a (i',j') = 1 := by
    dsimp [a]
    rw [polynomialSegreChartCoordinate_pivot,map_one]
  have hb : b (i,j) = 1 := by
    dsimp [b]
    rw [polynomialSegreChartCoordinate_pivot,map_one]
  have ht : ∀ st, b st = polynomialSegreOverlapTransition (R := R) i i' j j' * a st :=
    polynomialSegreOverlapCoordinates_rescale i i' j j'
  have hbu : IsUnit (b (i',j')) := by
    rw [ht,ha,mul_one]
    exact polynomialSegreOverlapTransition_isUnit i i' j j'
  have he := polynomialSpecCoordinatesToProj_rescale
    (algebraMap R (PolynomialSegreOverlapTensor (R := R) i i' j j')) a b
    (i',j') (i,j) ha hb hbu (polynomialSegreOverlapTransition (R := R) i i' j j') ht
  have hL : L.toRingHom.comp (algebraMap R (PolynomialSegreChartTensor (R := R) i j)) =
      algebraMap R (PolynomialSegreOverlapTensor (R := R) i i' j j') := by
    ext r
    exact L.commutes r
  have hQ : Q.toRingHom.comp (algebraMap R (PolynomialSegreChartTensor (R := R) i' j')) =
      algebraMap R (PolynomialSegreOverlapTensor (R := R) i i' j j') := by
    ext r
    exact Q.commutes r
  unfold polynomialSegreChartToProj
  rw [polynomialSpecCoordinatesToProj_comp,polynomialSpecCoordinatesToProj_comp,hL,hQ]
  exact he.symm

end VasiuICM
#print axioms VasiuICM.polynomialSegreChartToProj_overlap
