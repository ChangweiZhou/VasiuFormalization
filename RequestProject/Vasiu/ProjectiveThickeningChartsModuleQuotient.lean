import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The geometric extended-ideal ring quotient is exactly the ORIGINAL
coefficient-adic module quotient used by the actual Cech complexes. -/
noncomputable section
universe u v
open scoped Pointwise
namespace VasiuICM
variable (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]

def coefficientIdealModuleQuotientEquiv (I : Ideal R) :
    (B ⧸ (I • (⊤ : Submodule R B))) ≃ₗ[R] (B ⧸ I.map (algebraMap R B)) :=
  (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
    (Submodule.Quotient.restrictScalarsEquiv R (I.map (algebraMap R B)))

@[simp] theorem coefficientIdealModuleQuotientEquiv_mk (I : Ideal R) (b : B) :
    coefficientIdealModuleQuotientEquiv R B I (Submodule.Quotient.mk b) =
      Ideal.Quotient.mk (I.map (algebraMap R B)) b := by
  simp only [coefficientIdealModuleQuotientEquiv,LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk,Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

@[simp] theorem coefficientIdealModuleQuotientEquiv_symm_mk (I : Ideal R) (b : B) :
    (coefficientIdealModuleQuotientEquiv R B I).symm
      (Ideal.Quotient.mk (I.map (algebraMap R B)) b) = Submodule.Quotient.mk b := by
  apply (coefficientIdealModuleQuotientEquiv R B I).injective
  rw [LinearEquiv.apply_symm_apply,coefficientIdealModuleQuotientEquiv_mk]

theorem coefficientIdealModuleQuotientEquiv_factor {I J : Ideal R} (h : I ≤ J)
    (x : B ⧸ (I • (⊤ : Submodule R B))) :
    coefficientIdealModuleQuotientEquiv R B J
      (Submodule.factor (Submodule.smul_mono h le_rfl) x) =
      Ideal.Quotient.factor (Ideal.map_mono h)
        (coefficientIdealModuleQuotientEquiv R B I x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro b
  change coefficientIdealModuleQuotientEquiv R B J (Submodule.Quotient.mk b) =
    Ideal.Quotient.factor (Ideal.map_mono h)
      (coefficientIdealModuleQuotientEquiv R B I (Submodule.Quotient.mk b))
  rw [coefficientIdealModuleQuotientEquiv_mk,coefficientIdealModuleQuotientEquiv_mk]
  rfl

end VasiuICM
#print axioms VasiuICM.coefficientIdealModuleQuotientEquiv
#print axioms VasiuICM.coefficientIdealModuleQuotientEquiv_factor
