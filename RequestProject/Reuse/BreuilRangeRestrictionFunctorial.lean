import RequestProject.Reuse.NativeTensorMorphismFunctorial

/-! UNCOMPILED canonical restrictions of native tensor maps to actual Breuil ranges.
No operator tuple is selected or changed by these constructions. -/
noncomputable section
namespace VasiuICM
universe uA uQ uR uT
variable (A : Type uA) [CommRing A] (σ : A →+* A)
variable (Q : Type uQ) [AddCommGroup Q] [Module A Q]
variable (R : Type uR) [AddCommGroup R] [Module A R]
local instance brfQAdd : AddCommGroup (ringHomTensorCarrier A A σ Q) := ringHomTensorAddCommGroup A A σ Q
local instance brfQMod : Module A (ringHomTensorCarrier A A σ Q) := ringHomTensorTargetModule A A σ Q
local instance brfRAdd : AddCommGroup (ringHomTensorCarrier A A σ R) := ringHomTensorAddCommGroup A A σ R
local instance brfRMod : Module A (ringHomTensorCarrier A A σ R) := ringHomTensorTargetModule A A σ R

def breuilRangeRestriction
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R) (f : Q →ₗ[A] R)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q)) :
    LinearMap.range φ →ₗ[A] LinearMap.range φ' :=
  ((ringHomTensorMap A A σ Q R f).comp (LinearMap.range φ).subtype).codRestrict
    (LinearMap.range φ') (by
      intro q
      obtain ⟨x,hx⟩ := q.property
      exact ⟨f x,(hf x).symm.trans (congrArg (ringHomTensorMap A A σ Q R f) hx)⟩)

theorem breuilRangeRestriction_coe
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R) (f : Q →ₗ[A] R)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (q : LinearMap.range φ) :
    (breuilRangeRestriction A σ Q R φ φ' f hf q : ringHomTensorCarrier A A σ R) =
      ringHomTensorMap A A σ Q R f (q : ringHomTensorCarrier A A σ Q) := rfl

theorem breuilRangeRestriction_unique
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R) (f : Q →ₗ[A] R)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (h : LinearMap.range φ →ₗ[A] LinearMap.range φ')
    (hh : ∀ q, (h q : ringHomTensorCarrier A A σ R) =
      ringHomTensorMap A A σ Q R f (q : ringHomTensorCarrier A A σ Q)) :
    h = breuilRangeRestriction A σ Q R φ φ' f hf := by
  ext q
  exact hh q

theorem breuilRangeRestriction_identity
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q) :
    ∃ hi : ∀ q, ringHomTensorMap A A σ Q Q (LinearMap.id : Q →ₗ[A] Q) (φ q) = φ q,
      breuilRangeRestriction A σ Q Q φ φ LinearMap.id hi = LinearMap.id := by
  have hi : ∀ q, ringHomTensorMap A A σ Q Q (LinearMap.id : Q →ₗ[A] Q) (φ q) = φ q := by
    intro q
    rw [ringHomTensorMap_id]
    rfl
  refine ⟨hi,?_⟩
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change ringHomTensorMap A A σ Q Q (LinearMap.id : Q →ₗ[A] Q) q.val = q.val
  rw [ringHomTensorMap_id]
  rfl

variable (T : Type uT) [AddCommGroup T] [Module A T]
local instance brfTAdd : AddCommGroup (ringHomTensorCarrier A A σ T) := ringHomTensorAddCommGroup A A σ T
local instance brfTMod : Module A (ringHomTensorCarrier A A σ T) := ringHomTensorTargetModule A A σ T

theorem breuilRangeRestriction_composition
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
    (φ'' : T →ₗ[A] ringHomTensorCarrier A A σ T)
    (f : Q →ₗ[A] R) (g : R →ₗ[A] T)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (hg : ∀ r, ringHomTensorMap A A σ R T g (φ' r) = φ'' (g r)) :
    ∃ hgf : ∀ q, ringHomTensorMap A A σ Q T (g.comp f) (φ q) = φ'' ((g.comp f) q),
      breuilRangeRestriction A σ Q T φ φ'' (g.comp f) hgf =
        (breuilRangeRestriction A σ R T φ' φ'' g hg).comp
          (breuilRangeRestriction A σ Q R φ φ' f hf) := by
  have hgf : ∀ q, ringHomTensorMap A A σ Q T (g.comp f) (φ q) = φ'' ((g.comp f) q) := by
    intro q
    rw [ringHomTensorMap_comp]
    change ringHomTensorMap A A σ R T g (ringHomTensorMap A A σ Q R f (φ q)) = φ'' (g (f q))
    rw [hf,hg]
  refine ⟨hgf,?_⟩
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change ringHomTensorMap A A σ Q T (g.comp f) q.val =
    ringHomTensorMap A A σ R T g (ringHomTensorMap A A σ Q R f q.val)
  exact LinearMap.congr_fun (ringHomTensorMap_comp A A σ Q R T f g) q.val

end VasiuICM
#print axioms VasiuICM.breuilRangeRestriction
#print axioms VasiuICM.breuilRangeRestriction_coe
#print axioms VasiuICM.breuilRangeRestriction_unique
#print axioms VasiuICM.breuilRangeRestriction_identity
#print axioms VasiuICM.breuilRangeRestriction_composition
