import RequestProject.Vasiu.HomogeneousCubicChartCoefficientMap
import Mathlib.RingTheory.TensorProduct.Maps

/-! Explicit maps both ways between the actual scalar-extended cubic chart
and the actual mapped-coefficient cubic chart. No flatness assumption. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

instance homogeneousCubicChartAlgebra {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    Algebra R (HomogeneousCubicChartRing F hF j) :=
  (homogeneousCubicChartConstants F hF j).toAlgebra

variable {R : Type u} (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)

local instance mappedCubicChartAlgebra
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3) (i : Fin 3) :
    Algebra R (HomogeneousCubicChartRing G hG i) :=
  ((homogeneousCubicChartConstants G hG i).comp (algebraMap R S)).toAlgebra

local instance mappedCubicChartTower
    (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 3) (i : Fin 3) :
    IsScalarTower R S (HomogeneousCubicChartRing G hG i) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def homogeneousCubicChartCoefficientAlgHom : HomogeneousCubicChartRing F hF j →ₐ[R]
    HomogeneousCubicChartRing (MvPolynomial.map (algebraMap R S) F)
      (hF.map (algebraMap R S)) j where
  __ := homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j
  commutes' r := homogeneousCubicChartCoefficientMap_constant (algebraMap R S) F hF j r

def homogeneousCubicChartTensorForward :
    S ⊗[R] HomogeneousCubicChartRing F hF j →ₐ[S]
      HomogeneousCubicChartRing (MvPolynomial.map (algebraMap R S) F)
        (hF.map (algebraMap R S)) j :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    (homogeneousCubicChartCoefficientAlgHom S F hF j) (fun _ _ => Commute.all _ _)

theorem homogeneousCubicChartTensorForward_tmul (s : S) (x : HomogeneousCubicChartRing F hF j) :
    homogeneousCubicChartTensorForward S F hF j (s ⊗ₜ[R] x) =
      homogeneousCubicChartConstants (R := R) _ _ j s *
        homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j x := rfl

def homogeneousCubicChartTensorInverse :
    HomogeneousCubicChartRing (MvPolynomial.map (algebraMap R S) F)
      (hF.map (algebraMap R S)) j →ₐ[S] S ⊗[R] HomogeneousCubicChartRing F hF j := by
  let T := S ⊗[R] HomogeneousCubicChartRing F hF j
  let inc : HomogeneousCubicChartRing F hF j →ₐ[R] T := Algebra.TensorProduct.includeRight
  let a : Fin 3 → T := fun i => inc (homogeneousCubicChartCoordinate F hF j i)
  have hj : a j = 1 := by simp only [a,homogeneousCubicChartCoordinate_self,map_one]
  have hc : (algebraMap S T).comp (algebraMap R S) =
      inc.toRingHom.comp (homogeneousCubicChartConstants F hF j) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R S T r).symm.trans (inc.commutes r).symm
  have hz : MvPolynomial.eval₂Hom (algebraMap S T) a
      (MvPolynomial.map (algebraMap R S) F) = 0 := by
    rw [MvPolynomial.eval₂Hom_map_hom,hc]
    dsimp only [a]
    calc
      _ = inc.toRingHom (MvPolynomial.eval₂Hom
          (homogeneousCubicChartConstants F hF j)
          (homogeneousCubicChartCoordinate F hF j) F) :=
        (MvPolynomial.map_eval₂Hom (homogeneousCubicChartConstants F hF j)
          (homogeneousCubicChartCoordinate F hF j) inc.toRingHom F).symm
      _ = 0 := by rw [homogeneousCubicChart_coordinates_equation,map_zero]
  let e := homogeneousCubicChartEvaluation (MvPolynomial.map (algebraMap R S) F)
    (hF.map (algebraMap R S)) j (algebraMap S T) a hj hz
  exact { e with commutes' := fun s => homogeneousCubicChartEvaluation_constant _ _ _ _ _ _ _ s }

theorem homogeneousCubicChartTensorInverse_coordinate (i : Fin 3) :
    homogeneousCubicChartTensorInverse S F hF j
      (homogeneousCubicChartCoordinate (MvPolynomial.map (algebraMap R S) F)
        (hF.map (algebraMap R S)) j i) =
      1 ⊗ₜ[R] (homogeneousCubicChartCoordinate F hF j i) := by
  unfold homogeneousCubicChartTensorInverse
  simp only [AlgHom.coe_mk, homogeneousCubicChartEvaluation_coordinate, Algebra.TensorProduct.includeRight_apply]
end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartCoefficientAlgHom
#print axioms VasiuICM.homogeneousCubicChartTensorForward_tmul
#print axioms VasiuICM.homogeneousCubicChartTensorInverse
#print axioms VasiuICM.homogeneousCubicChartTensorInverse_coordinate
