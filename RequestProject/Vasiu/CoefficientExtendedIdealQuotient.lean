import RequestProject.Vasiu.ProjectiveThickeningChartsModuleQuotient
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Canonical coordinate identification of coefficient-module quotients with
the native ring-completion quotients at the extended ideal. No ring structure
is transported onto module completion. -/
noncomputable section
universe u
namespace VasiuICM
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
variable (a : Ideal R)

theorem coefficientExtendedIdeal_power_submodule (n : ℕ) :
    a^n • (⊤ : Submodule R B) =
      (((a.map (algebraMap R B))^n • (⊤ : Submodule B B))).restrictScalars R := by
  have hs : (a.map (algebraMap R B))^n • (⊤ : Submodule B B) =
      (a.map (algebraMap R B))^n := by ext x; simp
  rw [hs,Ideal.smul_top_eq_map,Ideal.map_pow]

def coefficientExtendedIdealQuotientEquiv (n : ℕ) :
    (B ⧸ (a^n • (⊤ : Submodule R B))) ≃ₗ[R]
      (B ⧸ ((a.map (algebraMap R B))^n • (⊤ : Submodule B B))) :=
  (Submodule.quotEquivOfEq _ _ (coefficientExtendedIdeal_power_submodule R B a n)).trans
    (Submodule.Quotient.restrictScalarsEquiv R _)

@[simp] theorem coefficientExtendedIdealQuotientEquiv_mk (n : ℕ) (b : B) :
    coefficientExtendedIdealQuotientEquiv R B a n (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk b := by
  simp only [coefficientExtendedIdealQuotientEquiv,LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk,Submodule.Quotient.restrictScalarsEquiv_mk]

theorem coefficientExtendedIdealQuotientEquiv_transition {m n : ℕ} (h : m ≤ n)
    (x : B ⧸ (a^n • (⊤ : Submodule R B))) :
    coefficientExtendedIdealQuotientEquiv R B a m (Submodule.factorPow a B h x) =
      Submodule.factorPow (a.map (algebraMap R B)) B h
        (coefficientExtendedIdealQuotientEquiv R B a n x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro b
  change coefficientExtendedIdealQuotientEquiv R B a m (Submodule.Quotient.mk b) = _
  rw [coefficientExtendedIdealQuotientEquiv_mk,coefficientExtendedIdealQuotientEquiv_mk]
  rfl

end VasiuICM
#print axioms VasiuICM.coefficientExtendedIdealQuotientEquiv
#print axioms VasiuICM.coefficientExtendedIdealQuotientEquiv_transition
