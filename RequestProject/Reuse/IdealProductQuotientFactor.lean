import RequestProject.Reuse.IdealProductQuotientEquiv

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (H I : Ideal A) (hHI : H ≤ I)

include hHI in
theorem idealModuleProduct_mono : idealModuleProduct A P H ≤ idealModuleProduct A P I :=
  Submodule.smul_mono hHI le_rfl

def idealProductQuotientFactor :
    (P ⧸ (H • (⊤ : Submodule A P))) →ₛₗ[Ideal.Quotient.factor hHI] (P ⧸ (I • (⊤ : Submodule A P))) :=
  { ((idealModuleProduct A P H).mapQ (idealModuleProduct A P I) LinearMap.id
      (idealModuleProduct_mono A P H I hHI)).toAddHom with
    map_smul' := by
      intro a x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := (idealModuleProduct A P H).mkQ_surjective x
      rfl }

theorem idealProductQuotientFactor_mk (v : P) :
    idealProductQuotientFactor A P H I hHI (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := I • (⊤ : Submodule A P)) v := rfl

variable (P' : Type*) [AddCommGroup P'] [Module A P']
theorem idealProductQuotientEquiv_factor (e : P ≃ₗ[A] P') (v : P ⧸ (H • (⊤ : Submodule A P))) :
    idealProductQuotientEquiv A P P' I e (idealProductQuotientFactor A P H I hHI v) =
      idealProductQuotientFactor A P' H I hHI (idealProductQuotientEquiv A P P' H e v) := by
  obtain ⟨v,rfl⟩ := (idealModuleProduct A P H).mkQ_surjective v
  rfl
end VasiuICM
