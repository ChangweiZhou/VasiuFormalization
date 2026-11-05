import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Group.Hom.Instances

/-! Additive cokernels of the native divided operator minus Hodge inclusion.
These are additive presentations; no group realization or linear quotient action is asserted. -/
noncomputable section
universe uA uP uP' uP''
namespace VasiuICM
variable {A : Type uA} [CommRing A] {σ : A →+* A}
variable {P : Type uP} [AddCommGroup P] [Module A P]
variable {P' : Type uP'} [AddCommGroup P'] [Module A P']
variable {P'' : Type uP''} [AddCommGroup P''] [Module A P'']

/-- The semilinear divided operator and linear inclusion can be subtracted as additive maps. -/
def windowAdditiveDifferential (Q : Submodule A P) (D : Q →ₛₗ[σ] P) : Q →+ P :=
  D.toAddMonoidHom - Q.subtype.toAddMonoidHom

/-- The differential retains the original operator and original inclusion. -/
theorem windowAdditiveDifferential_apply (Q : Submodule A P) (D : Q →ₛₗ[σ] P) (q : Q) :
    windowAdditiveDifferential Q D q = D q - (q : P) := rfl

/-- The actual additive range quotient, without an unsupported A-module structure. -/
abbrev windowAdditiveCokernel (Q : Submodule A P) (D : Q →ₛₗ[σ] P) :=
  P ⧸ (windowAdditiveDifferential Q D).range

/-- Native window morphism squares imply preservation of the actual additive differential range. -/
theorem windowAdditiveDifferential_range_le
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    (windowAdditiveDifferential Q D).range ≤
      (windowAdditiveDifferential Q' D').range.comap f.toAddMonoidHom := by
  rintro x ⟨q, rfl⟩
  refine ⟨fQ q, ?_⟩
  change D' (fQ q) - (fQ q : P') = f (D q - (q : P))
  rw [map_sub, hQ, hD]

/-- The quotient map is constructed from native morphism squares, not supplied separately. -/
def windowAdditiveCokernelMap
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    windowAdditiveCokernel Q D →+ windowAdditiveCokernel Q' D' :=
  QuotientAddGroup.map (windowAdditiveDifferential Q D).range
    (windowAdditiveDifferential Q' D').range f.toAddMonoidHom
    (windowAdditiveDifferential_range_le Q D Q' D' f fQ hQ hD)

/-- Every quotient generator maps by the original ambient map. -/
theorem windowAdditiveCokernelMap_mk
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) (x : P) :
    windowAdditiveCokernelMap Q D Q' D' f fQ hQ hD
        (QuotientAddGroup.mk' (windowAdditiveDifferential Q D).range x) =
      QuotientAddGroup.mk' (windowAdditiveDifferential Q' D').range (f x) := rfl

/-- Identity coherence is derived on the actual quotient. -/
theorem windowAdditiveCokernelMap_id (Q : Submodule A P) (D : Q →ₛₗ[σ] P) :
    windowAdditiveCokernelMap Q D Q D (LinearMap.id) (LinearMap.id)
      (fun _ => rfl) (fun _ => rfl) = AddMonoidHom.id (windowAdditiveCokernel Q D) := by
  apply AddMonoidHom.ext
  intro x
  exact QuotientAddGroup.induction_on x (fun _ => rfl)

/-- Composition coherence uses the same native Hodge maps and their derived composite squares. -/
theorem windowAdditiveCokernelMap_comp
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (Q'' : Submodule A P'') (D'' : Q'' →ₛₗ[σ] P'')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (g : P' →ₗ[A] P'') (gQ : Q' →ₗ[A] Q'')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q))
    (kQ : ∀ q : Q', (gQ q : P'') = g (q : P'))
    (kD : ∀ q : Q', g (D' q) = D'' (gQ q)) :
    (windowAdditiveCokernelMap Q' D' Q'' D'' g gQ kQ kD).comp
        (windowAdditiveCokernelMap Q D Q' D' f fQ hQ hD) =
      windowAdditiveCokernelMap Q D Q'' D'' (g.comp f) (gQ.comp fQ)
        (fun q => (kQ (fQ q)).trans (congrArg g (hQ q)))
        (fun q => (congrArg g (hD q)).trans (kD (fQ q))) := by
  apply AddMonoidHom.ext
  intro x
  exact QuotientAddGroup.induction_on x (fun _ => rfl)
end VasiuICM
