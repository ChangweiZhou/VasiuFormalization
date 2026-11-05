import RequestProject.Reuse.WittRestrictedCoefficientIdealLinear
noncomputable section
namespace VasiuICM
universe uR uA uB
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B) (hmap : Ideal.map f J ≤ K)
  (α : R →+* WittVector p A) (β : R →+* WittVector p B)
  (hαβ : (WittVector.map (p := p) f).comp α = β)

theorem wittRestrictedCoefficientIdealMap_injective_of_injOn (hf : Set.InjOn f (J : Set A)) :
    Function.Injective (wittRestrictedCoefficientIdealMap p A B f J K hmap) := by
  intro x y hxy
  apply Subtype.ext
  apply WittVector.ext
  intro i
  apply hf (x.property.1 i) (y.property.1 i)
  exact congrArg (fun z : wittRestrictedIdeal p B K => (z : WittVector p B).coeff i) hxy

def wittRestrictedCoefficientIdealLinearEquivOfInjOn (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    wittRestrictedIdeal p A J ≃ₗ[R] wittRestrictedIdeal p B K := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact LinearEquiv.ofBijective (wittRestrictedCoefficientIdealLinearMap p R A B f J K hmap α β hαβ)
    ⟨wittRestrictedCoefficientIdealMap_injective_of_injOn p A B f J K hmap hf,
      wittRestrictedCoefficientIdealMap_surjective p A B f J K hmap hlift n hn⟩

theorem wittRestrictedCoefficientIdealLinearEquivOfInjOn_coe (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p A J) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    (wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn z : WittVector p B) = WittVector.map f z := by
  rfl

theorem wittRestrictedCoefficientIdealLinearEquivOfInjOn_symm_coe (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p B K) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    WittVector.map f ((wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn).symm z : WittVector p A) = (z : WittVector p B) := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact congrArg (fun w : wittRestrictedIdeal p B K => (w : WittVector p B)) ((wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn).apply_symm_apply z)

end VasiuICM
