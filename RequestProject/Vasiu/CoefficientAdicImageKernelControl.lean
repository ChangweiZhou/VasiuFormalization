import RequestProject.Vasiu.CoefficientAdicCochainFunctor

/-! Literal kernel transition control for the coefficient-adic quotient of
an actual image inclusion. A controlled preimage is an explicit input here;
the projective matrix application supplies it by uniform Artin--Rees. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

theorem coefficientAdic_image_kernel_transition_zero
    (M V : ModuleCat.{u} R) (F : M ⟶ V) {a b : ℕ} (hab : a ≤ b)
    (hlift : ∀ y : V, y ∈ I ^ b • (⊤ : Submodule R V) →
      y ∈ LinearMap.range F.hom →
      ∃ x : M, x ∈ I ^ a • (⊤ : Submodule R M) ∧ F x = y)
    (z : (coefficientAdicQuotientFunctor R I b).obj (ModuleCat.of R (LinearMap.range F.hom)))
    (hz : (coefficientAdicQuotientFunctor R I b).map
      (ModuleCat.ofHom (LinearMap.range F.hom).subtype) z = 0) :
    (coefficientAdicQuotientTransition R I hab).app
      (ModuleCat.of R (LinearMap.range F.hom)) z = 0 := by
  revert hz
  refine Submodule.Quotient.induction_on _ z ?_
  intro y hy
  change (Submodule.Quotient.mk (y : V) : CoefficientAdicModuleQuotient R I V b) = 0 at hy
  have hyhigh : (y : V) ∈ I ^ b • (⊤ : Submodule R V) :=
    (Submodule.Quotient.mk_eq_zero _).mp hy
  obtain ⟨x,hx,hFx⟩ := hlift y hyhigh y.property
  change (Submodule.Quotient.mk y :
    CoefficientAdicModuleQuotient R I (ModuleCat.of R (LinearMap.range F.hom)) a) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have he : F.hom.rangeRestrict x = y := by
    apply Subtype.ext
    exact hFx
  rw [← he]
  exact linearMap_mem_ideal_smul_top (I ^ a) F.hom.rangeRestrict hx

end VasiuICM
#print axioms VasiuICM.coefficientAdic_image_kernel_transition_zero
