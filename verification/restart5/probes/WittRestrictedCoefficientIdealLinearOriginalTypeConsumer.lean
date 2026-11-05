import RequestProject.Reuse.WittRestrictedCoefficientIdealLinear
noncomputable section
namespace VasiuICM
universe uR uA uB
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B) (hmap : Ideal.map f J ≤ K)
  (α : R →+* WittVector p A) (β : R →+* WittVector p B)
  (hαβ : (WittVector.map (p := p) f).comp α = β)

def wittRestrictedCoefficientIdealLinearMap_original_type :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    wittRestrictedIdeal p A J →ₗ[R] wittRestrictedIdeal p B K := by
  exact wittRestrictedCoefficientIdealLinearMap p R A B f J K hmap α β hαβ

def wittRestrictedCoefficientIdealLinearEquiv_original_type (hf : Function.Injective f)
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    wittRestrictedIdeal p A J ≃ₗ[R] wittRestrictedIdeal p B K := by
  exact wittRestrictedCoefficientIdealLinearEquiv p R A B f J K hmap α β hαβ hf hlift n hn

theorem wittRestrictedCoefficientIdealLinearEquiv_coe_original_type (hf : Function.Injective f)
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p A J) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    (wittRestrictedCoefficientIdealLinearEquiv p R A B f J K hmap α β hαβ hf hlift n hn z : WittVector p B) = WittVector.map f z := by
  exact wittRestrictedCoefficientIdealLinearEquiv_coe p R A B f J K hmap α β hαβ hf hlift n hn z

end VasiuICM
