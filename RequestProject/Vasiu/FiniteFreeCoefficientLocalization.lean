import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Literal coefficientwise localization of a finite free module. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable (S : Type u) [CommRing S] (T : Type v) [CommRing T] [Algebra S T]
variable (J : Type w) [Fintype J]

def finiteFreeCoefficientMap : (J → S) →ₗ[S] (J → T) :=
  LinearMap.compLeft (Algebra.linearMap S T) J

@[simp] theorem finiteFreeCoefficientMap_apply (x : J → S) (j : J) :
    finiteFreeCoefficientMap S T J x j = algebraMap S T (x j) := rfl

instance finiteFreeCoefficientMap_isLocalizedModule (U : Submonoid S) [IsLocalization U T] :
    IsLocalizedModule U (finiteFreeCoefficientMap S T J) := by
  classical
  let e : T ⊗[S] (J → S) ≃ₗ[S] (J → T) :=
    (TensorProduct.piScalarRight S T T J).restrictScalars S
  have he : e.toLinearMap.comp (TensorProduct.mk S T (J → S) 1) =
      finiteFreeCoefficientMap S T J := by
    ext x j
    simp [e,TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul,
      finiteFreeCoefficientMap,_root_.Algebra.smul_def]
  rw [← he]
  exact IsLocalizedModule.of_linearEquiv U (TensorProduct.mk S T (J → S) 1) e

end VasiuICM
#print axioms VasiuICM.finiteFreeCoefficientMap_isLocalizedModule
