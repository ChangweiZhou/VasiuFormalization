import RequestProject.Reuse.WindowAdditiveSemilinearCokernel
noncomputable section
namespace VasiuICM
universe uA uB uC uP uP' uP''
variable {A : Type uA} {B : Type uB} {C : Type uC} [CommRing A] [CommRing B] [CommRing C]
  {σ : A →+* A} {τ : B →+* B} {υ : C →+* C} {r : A →+* B} {s : B →+* C}
  {P : Type uP} [AddCommGroup P] [Module A P]
  {P' : Type uP'} [AddCommGroup P'] [Module B P']
  {P'' : Type uP''} [AddCommGroup P''] [Module C P'']

/-- The quotient map is constructed from native morphism squares, not supplied separately. -/
def windowAdditiveSemilinearCokernelMap
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule B P') (D' : Q' →ₛₗ[τ] P')
    (f : P →ₛₗ[r] P') (fQ : Q →ₛₗ[r] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    windowAdditiveCokernel Q D →+ windowAdditiveCokernel Q' D' :=
  QuotientAddGroup.map (windowAdditiveDifferential Q D).range
    (windowAdditiveDifferential Q' D').range f.toAddMonoidHom
    (windowAdditiveDifferential_range_le_semilinear Q D Q' D' f fQ hQ hD)

/-- Every quotient generator maps by the original ambient map. -/
theorem windowAdditiveSemilinearCokernelMap_mk
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule B P') (D' : Q' →ₛₗ[τ] P')
    (f : P →ₛₗ[r] P') (fQ : Q →ₛₗ[r] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) (x : P) :
    windowAdditiveSemilinearCokernelMap Q D Q' D' f fQ hQ hD
        (QuotientAddGroup.mk' (windowAdditiveDifferential Q D).range x) =
      QuotientAddGroup.mk' (windowAdditiveDifferential Q' D').range (f x) := rfl

/-- Identity coherence is derived on the actual quotient. -/
theorem windowAdditiveSemilinearCokernelMap_id (Q : Submodule A P) (D : Q →ₛₗ[σ] P) :
    windowAdditiveSemilinearCokernelMap Q D Q D (LinearMap.id) (LinearMap.id)
      (fun _ => rfl) (fun _ => rfl) = AddMonoidHom.id (windowAdditiveCokernel Q D) := by
  apply AddMonoidHom.ext
  intro x
  exact QuotientAddGroup.induction_on x (fun _ => rfl)

/-- Composition coherence uses the same native Hodge maps and their derived composite squares. -/
theorem windowAdditiveSemilinearCokernelMap_comp
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule B P') (D' : Q' →ₛₗ[τ] P')
    (Q'' : Submodule C P'') (D'' : Q'' →ₛₗ[υ] P'')
    (f : P →ₛₗ[r] P') (fQ : Q →ₛₗ[r] Q')
    (g : P' →ₛₗ[s] P'') (gQ : Q' →ₛₗ[s] Q'')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q))
    (kQ : ∀ q : Q', (gQ q : P'') = g (q : P'))
    (kD : ∀ q : Q', g (D' q) = D'' (gQ q)) :
    letI : RingHomCompTriple r s (s.comp r) := ⟨rfl⟩
    (windowAdditiveSemilinearCokernelMap Q' D' Q'' D'' g gQ kQ kD).comp
        (windowAdditiveSemilinearCokernelMap Q D Q' D' f fQ hQ hD) =
      windowAdditiveSemilinearCokernelMap Q D Q'' D'' (g.comp f) (gQ.comp fQ)
        (fun q => (kQ (fQ q)).trans (congrArg g (hQ q)))
        (fun q => (congrArg g (hD q)).trans (kD (fQ q))) := by
  letI : RingHomCompTriple r s (s.comp r) := ⟨rfl⟩
  apply AddMonoidHom.ext
  intro x
  exact QuotientAddGroup.induction_on x (fun _ => rfl)
end VasiuICM
