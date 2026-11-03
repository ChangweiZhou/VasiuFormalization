import RequestProject.Reuse.FiniteCoordinateIdealQuotient
import RequestProject.Reuse.IdealProductQuotientFactor

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)

def originalCoordinateQuotientEquiv (I : Ideal A) :
    (P ⧸ (I • (⊤ : Submodule A P))) ≃ₗ[A ⧸ I] ((l → A ⧸ I) × (t → A ⧸ I)) :=
  (idealProductQuotientEquiv A P ((l → A) × (t → A)) I e.symm).trans
    (finiteCoordinateIdealQuotientEquiv A I l t)

theorem originalCoordinateQuotientEquiv_mk (I : Ideal A) (v : P) :
    originalCoordinateQuotientEquiv A P l t e I (Submodule.Quotient.mk v) =
      finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t (e.symm v) := rfl

theorem originalCoordinateQuotientEquiv_factor (H I : Ideal A) (hHI : H ≤ I)
    (v : P ⧸ (H • (⊤ : Submodule A P))) :
    originalCoordinateQuotientEquiv A P l t e I (idealProductQuotientFactor A P H I hHI v) =
      finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t
        (originalCoordinateQuotientEquiv A P l t e H v) := by
  obtain ⟨v,rfl⟩ := (idealModuleProduct A P H).mkQ_surjective v
  rfl
end VasiuICM
