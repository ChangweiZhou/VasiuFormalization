import RequestProject.Vasiu.ProjectiveFormalFreeFinsuppQuotient
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! The actual coefficient quotient of a finite function module, with
pointwise readback. No Laurent-term finiteness is assumed. -/
noncomputable section
universe u v
namespace VasiuICM
variable (R : Type u) [CommRing R] (E : Type v) [Finite E] (I : Ideal R)

def finiteFunctionCoefficientQuotientEquiv :
    ((E → R) ⧸ (I • (⊤ : Submodule R (E → R)))) ≃ₗ[R] (E → R ⧸ I) := by
  let e := (Finsupp.linearEquivFunOnFinite R R E).symm
  have h : (I • (⊤ : Submodule R (E → R))).map e.toLinearMap =
      I • (⊤ : Submodule R (E →₀ R)) := by
    rw [Submodule.map_smul'',Submodule.map_top,e.range]
  exact (Submodule.Quotient.equiv _ _ e h).trans
    ((finsuppCoefficientQuotientEquiv R E I).trans
      (Finsupp.linearEquivFunOnFinite R (R ⧸ I) E))

@[simp] theorem finiteFunctionCoefficientQuotientEquiv_mk (s : E → R) (e : E) :
    finiteFunctionCoefficientQuotientEquiv R E I (Submodule.Quotient.mk s) e =
      Ideal.Quotient.mk I (s e) := by
  change finsuppCoefficientReduction R E I
    ((Finsupp.linearEquivFunOnFinite R R E).symm s) e = _
  simp only [finsuppCoefficientReduction,Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply,Algebra.linearMap_apply,Ideal.Quotient.algebraMap_eq,
    Finsupp.linearEquivFunOnFinite_symm_apply]

end VasiuICM
#print axioms VasiuICM.finiteFunctionCoefficientQuotientEquiv
#print axioms VasiuICM.finiteFunctionCoefficientQuotientEquiv_mk
