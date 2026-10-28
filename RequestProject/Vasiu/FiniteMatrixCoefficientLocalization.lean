import RequestProject.Vasiu.FiniteFreeCoefficientLocalization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis

noncomputable section
universe u v w w'
namespace VasiuICM
variable (S : Type u) [CommRing S] (T : Type v) [CommRing T] [Algebra S T]
variable {J : Type w} [Fintype J] {K : Type w'} [Fintype K]

/-- The literal finite matrix with each original coefficient mapped to T. -/
def finiteMatrixCoefficientMap (f : (J → S) →ₗ[S] (K → S)) :
    (J → T) →ₗ[T] (K → T) :=
  Fintype.linearCombination T (fun j k => algebraMap S T (f (Pi.basisFun S J j) k))

@[simp] theorem finiteMatrixCoefficientMap_apply
    (f : (J → S) →ₗ[S] (K → S)) (x : J → T) (k : K) :
    finiteMatrixCoefficientMap S T f x k =
      ∑ j, x j * algebraMap S T (f (Pi.basisFun S J j) k) := by
  simp [finiteMatrixCoefficientMap,Fintype.linearCombination_apply,Finset.sum_apply]

theorem finiteMatrixCoefficientMap_square (f : (J → S) →ₗ[S] (K → S)) :
    ((finiteMatrixCoefficientMap S T f).restrictScalars S).comp
      (finiteFreeCoefficientMap S T J) =
      (finiteFreeCoefficientMap S T K).comp f := by
  classical
  apply (Pi.basisFun S J).ext
  intro j
  have hsingle : finiteFreeCoefficientMap S T J (Pi.basisFun S J j) =
      Pi.single j (1 : T) := by
    ext k
    simp [Pi.basisFun_apply,Pi.single_apply]
  change finiteMatrixCoefficientMap S T f
      (finiteFreeCoefficientMap S T J (Pi.basisFun S J j)) = _
  rw [hsingle]
  change Fintype.linearCombination T
      (fun j k => algebraMap S T (f (Pi.basisFun S J j) k)) (Pi.single j 1) = _
  rw [Fintype.linearCombination_apply_single,one_smul]
  rfl

/-- The explicit finite matrix is the SAME canonical localized linear map. -/
theorem finiteMatrixCoefficientMap_eq_localizedMap (U : Submonoid S) [IsLocalization U T]
    (f : (J → S) →ₗ[S] (K → S)) :
    (finiteMatrixCoefficientMap S T f).restrictScalars S =
      IsLocalizedModule.map U (finiteFreeCoefficientMap S T J)
        (finiteFreeCoefficientMap S T K) f := by
  apply IsLocalizedModule.linearMap_ext U (finiteFreeCoefficientMap S T J)
    (finiteFreeCoefficientMap S T K)
  rw [IsLocalizedModule.map_comp]
  exact finiteMatrixCoefficientMap_square S T f

end VasiuICM
#print axioms VasiuICM.finiteMatrixCoefficientMap_eq_localizedMap
