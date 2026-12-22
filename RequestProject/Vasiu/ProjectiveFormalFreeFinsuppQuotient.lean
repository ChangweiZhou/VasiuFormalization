import RequestProject.Vasiu.ProjectiveFormalFreeCoefficientMap
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Coefficient reduction for arbitrary Finsupp index types, using FINITE
SUPPORT, not finiteness of the exponent set or the Laurent term. -/
noncomputable section
universe u v
namespace VasiuICM
variable (R : Type u) [CommRing R] (E : Type v) (I : Ideal R)

theorem finsupp_mem_ideal_smul_top_iff (p : E →₀ R) :
    p ∈ I • (⊤ : Submodule R (E →₀ R)) ↔ ∀ e, p e ∈ I := by
  classical
  constructor
  · intro hp
    refine Submodule.smul_induction_on hp ?_ ?_
    · intro r hr p hp e
      change r * p e ∈ I
      exact I.mul_mem_right _ hr
    · intro p q hp hq e
      exact I.add_mem (hp e) (hq e)
  · intro hp
    rw [← p.sum_single]
    apply Submodule.sum_mem
    intro e he
    have h := Submodule.smul_mem_smul (hp e)
      (Submodule.mem_top : (Finsupp.single e (1 : R) : E →₀ R) ∈ (⊤ : Submodule R (E →₀ R)))
    simpa only [Finsupp.smul_single,smul_eq_mul,mul_one] using! h

def finsuppCoefficientReduction : (E →₀ R) →ₗ[R] E →₀ (R ⧸ I) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R (R ⧸ I))

theorem finsuppCoefficientReduction_surjective :
    Function.Surjective (finsuppCoefficientReduction R E I) :=
  Finsupp.mapRange_surjective (Ideal.Quotient.mk I) (map_zero _)
    Ideal.Quotient.mk_surjective

theorem finsuppCoefficientReduction_kernel :
    LinearMap.ker (finsuppCoefficientReduction R E I) =
      I • (⊤ : Submodule R (E →₀ R)) := by
  ext p
  rw [finsupp_mem_ideal_smul_top_iff]
  change finsuppCoefficientReduction R E I p = 0 ↔ _
  rw [Finsupp.ext_iff]
  simp only [finsuppCoefficientReduction,Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply,Finsupp.zero_apply,Algebra.linearMap_apply,
    Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem]

def finsuppCoefficientQuotientEquiv :
    ((E →₀ R) ⧸ (I • (⊤ : Submodule R (E →₀ R)))) ≃ₗ[R] E →₀ (R ⧸ I) :=
  (Submodule.quotEquivOfEq _ _ (finsuppCoefficientReduction_kernel R E I).symm).trans
    ((finsuppCoefficientReduction R E I).quotKerEquivOfSurjective
      (finsuppCoefficientReduction_surjective R E I))

@[simp] theorem finsuppCoefficientQuotientEquiv_mk (p : E →₀ R) :
    finsuppCoefficientQuotientEquiv R E I (Submodule.Quotient.mk p) =
      finsuppCoefficientReduction R E I p := rfl

end VasiuICM
#print axioms VasiuICM.finsupp_mem_ideal_smul_top_iff
#print axioms VasiuICM.finsuppCoefficientQuotientEquiv
