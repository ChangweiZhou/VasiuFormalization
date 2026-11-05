import RequestProject.Reuse.WindowAdditiveOperatorCokernel

noncomputable section
namespace VasiuICM
universe uA uB uP uP'
variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
  {σ : A →+* A} {τ : B →+* B} {r : A →+* B}
  {P : Type uP} [AddCommGroup P] [Module A P]
  {P' : Type uP'} [AddCommGroup P'] [Module B P']

/-- Changing-scalar native squares preserve the actual additive differential range. -/
theorem windowAdditiveDifferential_range_le_semilinear
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule B P') (D' : Q' →ₛₗ[τ] P')
    (f : P →ₛₗ[r] P') (fQ : Q →ₛₗ[r] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    (windowAdditiveDifferential Q D).range ≤
      (windowAdditiveDifferential Q' D').range.comap f.toAddMonoidHom := by
  rintro x ⟨q,rfl⟩
  refine ⟨fQ q, ?_⟩
  change D' (fQ q) - (fQ q : P') = f (D q - (q:P))
  rw [map_sub,hQ,hD]

end VasiuICM
