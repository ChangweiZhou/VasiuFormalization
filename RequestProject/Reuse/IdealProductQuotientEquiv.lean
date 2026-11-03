import RequestProject.Reuse.IdealModuleProductEquiv
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (I : Ideal A)

def idealProductQuotientEquiv (e : P ≃ₗ[A] P') :
    (P ⧸ (I • (⊤ : Submodule A P))) ≃ₗ[A ⧸ I] (P' ⧸ (I • (⊤ : Submodule A P'))) :=
  { (Submodule.Quotient.equiv (idealModuleProduct A P I) (idealModuleProduct A P' I)
      e (idealModuleProduct_equiv_map A P P' I e)).toAddEquiv with
    map_smul' := by
      intro a x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := (idealModuleProduct A P I).mkQ_surjective x
      change Submodule.Quotient.mk (p := idealModuleProduct A P' I) (e (a • x)) =
        Submodule.Quotient.mk (p := idealModuleProduct A P' I) (a • e x)
      rw [e.map_smul] }

theorem idealProductQuotientEquiv_mk (e : P ≃ₗ[A] P') (v : P) :
    idealProductQuotientEquiv A P P' I e (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := I • (⊤ : Submodule A P')) (e v) := rfl
end VasiuICM
