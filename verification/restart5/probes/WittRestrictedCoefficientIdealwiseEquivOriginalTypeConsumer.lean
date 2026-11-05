import RequestProject.Reuse.WittRestrictedCoefficientIdealwiseEquiv
noncomputable section
namespace VasiuICM
namespace WittRestrictedCoefficientIdealwiseEquivOriginalConsumer
universe uR uA uB
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B) (hmap : Ideal.map f J ≤ K)
  (α : R →+* WittVector p A) (β : R →+* WittVector p B)
  (hαβ : (WittVector.map (p := p) f).comp α = β)

theorem wittRestrictedCoefficientIdealMap_injective_of_injOn_originalType (hf : Set.InjOn f (J : Set A)) :
    Function.Injective (wittRestrictedCoefficientIdealMap p A B f J K hmap) := by
  exact wittRestrictedCoefficientIdealMap_injective_of_injOn p A B f J K hmap hf

def wittRestrictedCoefficientIdealLinearEquivOfInjOn_originalType (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    wittRestrictedIdeal p A J ≃ₗ[R] wittRestrictedIdeal p B K := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn

theorem wittRestrictedCoefficientIdealLinearEquivOfInjOn_coe_originalType (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p A J) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    (wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn z : WittVector p B) = WittVector.map f z := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact wittRestrictedCoefficientIdealLinearEquivOfInjOn_coe p R A B f J K hmap α β hαβ hf hlift n hn z

theorem wittRestrictedCoefficientIdealLinearEquivOfInjOn_symm_coe_originalType (hf : Set.InjOn f (J : Set A))
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p B K) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α
    letI := Module.compHom (wittRestrictedIdeal p B K) β
    WittVector.map f ((wittRestrictedCoefficientIdealLinearEquivOfInjOn p R A B f J K hmap α β hαβ hf hlift n hn).symm z : WittVector p A) = (z : WittVector p B) := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact wittRestrictedCoefficientIdealLinearEquivOfInjOn_symm_coe p R A B f J K hmap α β hαβ hf hlift n hn z

end WittRestrictedCoefficientIdealwiseEquivOriginalConsumer
end VasiuICM
