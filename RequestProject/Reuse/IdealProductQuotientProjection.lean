import RequestProject.Reuse.IdealProductQuotientFactor

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P] (I : Ideal A)

def idealProductQuotientProjection : P →ₛₗ[Ideal.Quotient.mk I] (P ⧸ (I • (⊤ : Submodule A P))) :=
  { (I • (⊤ : Submodule A P)).mkQ.toAddHom with
    map_smul' := fun _ _ => rfl }

theorem idealProductQuotientProjection_apply (v : P) :
    idealProductQuotientProjection A P I v = Submodule.Quotient.mk v := rfl

theorem idealProductQuotientProjection_kernel :
    LinearMap.ker (idealProductQuotientProjection A P I) = idealModuleProduct A P I := by
  ext v
  exact Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule A P))

theorem idealProductQuotientProjection_surjective :
    Function.Surjective (idealProductQuotientProjection A P I) :=
  (I • (⊤ : Submodule A P)).mkQ_surjective
theorem idealProductQuotientPreimage_scalar_mem
    (V : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P)))) (a : I) (v : P) :
    (a:A) • v ∈ V.comap (idealProductQuotientProjection A P I) := by
  change idealProductQuotientProjection A P I ((a:A) • v) ∈ V
  rw [LinearMap.map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.mpr a.property, zero_smul]
  exact V.zero_mem
end VasiuICM
