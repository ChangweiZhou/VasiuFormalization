import RequestProject.Reuse.PrincipalQuotientTensorAction
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A)
  {ι : Type*} (b : Module.Basis ι A T)

def principalNormalQuotientBasis :
    letI := principalNormalQuotientModule A L T E
    Module.Basis ι (A ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) := by
  letI := principalNormalQuotientModule A L T E
  exact (principalQuotientBasis A T E b).map (principalNormalQuotientResidueEquiv A L T E).symm

theorem principalNormalQuotientBasis_apply (i : ι) :
    principalNormalQuotientBasis A L T E b i =
      (Submodule.Quotient.mk (0,b i) : (L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) := by
  letI := principalNormalQuotientModule A L T E
  apply (principalNormalQuotientResidueEquiv A L T E).injective
  simp only [principalNormalQuotientBasis, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, principalQuotientBasis_apply,
    principalNormalQuotientResidueEquiv_mk]

include b in
theorem principalNormalQuotient_finite_free [Finite ι] :
    letI := principalNormalQuotientModule A L T E
    Module.Finite (A ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) ∧
    Module.Free (A ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) := by
  letI := principalNormalQuotientModule A L T E
  exact ⟨Module.Finite.of_basis (principalNormalQuotientBasis A L T E b),
    Module.Free.of_basis (principalNormalQuotientBasis A L T E b)⟩

end VasiuICM
