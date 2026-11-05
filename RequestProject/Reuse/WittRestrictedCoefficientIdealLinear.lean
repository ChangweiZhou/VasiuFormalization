import RequestProject.Reuse.WittRestrictedCoefficientIdealLift
noncomputable section
namespace VasiuICM
universe uR uA uB
variable (p : ℕ) [Fact p.Prime] (R : Type uR) [CommRing R]
  (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B) (hmap : Ideal.map f J ≤ K)
  (α : R →+* WittVector p A) (β : R →+* WittVector p B)
  (hαβ : (WittVector.map (p := p) f).comp α = β)

/-- The actual coefficient map is linear for compatible native source actions. -/
def wittRestrictedCoefficientIdealLinearMap :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    wittRestrictedIdeal p A J →ₗ[R] wittRestrictedIdeal p B K := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  refine { toFun := wittRestrictedCoefficientIdealMap p A B f J K hmap
           map_add' := (wittRestrictedCoefficientIdealMap p A B f J K hmap).map_add
           map_smul' := ?_ }
  intro r z
  apply Subtype.ext
  change WittVector.map f (α r * (z : WittVector p A)) = β r * WittVector.map f (z : WittVector p A)
  rw [map_mul]
  rw [show WittVector.map f (α r) = β r from congrArg (fun h : R →+* WittVector p B => h r) hαβ]

/-- Injectivity and coefficientwise ideal lifts give a genuine native linear equivalence. -/
def wittRestrictedCoefficientIdealLinearEquiv (hf : Function.Injective f)
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    wittRestrictedIdeal p A J ≃ₗ[R] wittRestrictedIdeal p B K := by
  letI := Module.compHom (wittRestrictedIdeal p A J) α
  letI := Module.compHom (wittRestrictedIdeal p B K) β
  exact LinearEquiv.ofBijective (wittRestrictedCoefficientIdealLinearMap p R A B f J K hmap α β hαβ)
    ⟨wittRestrictedCoefficientIdealMap_injective p A B f J K hmap hf,
     wittRestrictedCoefficientIdealMap_surjective p A B f J K hmap hlift n hn⟩

/-- The equivalence retains the literal underlying Witt map. -/
theorem wittRestrictedCoefficientIdealLinearEquiv_coe (hf : Function.Injective f)
    (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (n : ℕ) (hn : K^n = ⊥) (z : wittRestrictedIdeal p A J) :
    letI := Module.compHom (wittRestrictedIdeal p A J) α;
    letI := Module.compHom (wittRestrictedIdeal p B K) β;
    (wittRestrictedCoefficientIdealLinearEquiv p R A B f J K hmap α β hαβ hf hlift n hn z : WittVector p B) = WittVector.map f z := by
  rfl

end VasiuICM
