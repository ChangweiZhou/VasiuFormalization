import RequestProject.Vasiu.ProjectiveFormalFreeTopFiniteCoordinates
import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite

/-! Actual native positive-degree top homology, with its finite free
negative-exponent coefficient model. Parameter q gives N=q+2 and degree
q+1, deliberately excluding N=1/native degree zero. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (q : ℕ) (n : ℤ)

def orderedLaurentPositiveTopHomologyQuotientEquiv :
    (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1) ≃ₗ[R]
      (OrderedLaurentWeightTerm R (q+2) (q+2) n ⧸
        LinearMap.range (orderedLaurentWeightDifferential R (q+2) (q+1) n)) := by
  let K := orderedLaurentWeightCochainComplex R (q+2) n
  let S := K.sc' q (q+1) (q+2)
  let e := K.homologyIsoSc' q (q+1) (q+2)
    (CochainComplex.prev_nat_succ q) (CochainComplex.next ℕ (q+1))
  have hf : S.f.hom = orderedLaurentWeightDifferential R (q+2) (q+1) n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R (q+2) n q)
  have hg : S.g.hom = orderedLaurentWeightDifferential R (q+2) (q+2) n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R (q+2) n (q+1))
  have hgzero : S.g = 0 := by
    apply ModuleCat.hom_ext
    rw [hg]
    exact orderedLaurentWeightDifferential_top_zero R (q+2) n
  let e' := (e ≪≫ S.asIsoHomologyι hgzero ≪≫ S.moduleCatOpcyclesIso).toLinearEquiv
  exact e'.trans (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hf))

def orderedLaurentPositiveTopHomologyFiniteCoordinates :
    (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1) ≃ₗ[R]
      ((negativeLaurentWeights (q+2) n) → R) :=
  (orderedLaurentPositiveTopHomologyQuotientEquiv R q n).trans
    (orderedLaurentTopQuotientFiniteCoordinates R (q+1) n)

theorem orderedLaurentPositiveTopHomology_free :
    Module.Free R ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) := by
  letI : Fintype (negativeLaurentWeights (q+2) n) :=
    (negativeLaurentWeights_finite (q+2) n).fintype
  exact Module.Free.of_equiv (orderedLaurentPositiveTopHomologyFiniteCoordinates R q n).symm

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTopHomologyQuotientEquiv
#print axioms VasiuICM.orderedLaurentPositiveTopHomology_free
