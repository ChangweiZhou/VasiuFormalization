import RequestProject.Reuse.IdealProductQuotientEquiv
import RequestProject.Reuse.IdealProductQuotientProjection

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (I : Ideal A)

def idealProductQuotientMap (g : P →ₗ[A] P') :
    (P ⧸ (I • (⊤ : Submodule A P))) →ₗ[A ⧸ I] (P' ⧸ (I • (⊤ : Submodule A P'))) :=
  { ((idealModuleProduct A P I).mapQ (idealModuleProduct A P' I) g
      (Submodule.map_le_iff_le_comap.mp (idealModuleProduct_map_le A P P' I g))).toAddHom with
    map_smul' := by
      intro a x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := (idealModuleProduct A P I).mkQ_surjective x
      change Submodule.Quotient.mk (p := idealModuleProduct A P' I) (g (a • x)) =
        Submodule.Quotient.mk (p := idealModuleProduct A P' I) (a • g x)
      rw [g.map_smul] }

theorem idealProductQuotientMap_projection (g : P →ₗ[A] P') (v : P) :
    idealProductQuotientMap A P P' I g (idealProductQuotientProjection A P I v) =
      idealProductQuotientProjection A P' I (g v) := rfl
end VasiuICM
