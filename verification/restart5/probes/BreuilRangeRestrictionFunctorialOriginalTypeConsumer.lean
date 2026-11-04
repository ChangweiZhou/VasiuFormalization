import RequestProject.Reuse.BreuilRangeRestrictionFunctorial
noncomputable section
namespace VasiuICM.Consumer
variable (A : Type*) [CommRing A] (σ : A →+* A)
variable (Q : Type*) [AddCommGroup Q] [Module A Q]
variable (R : Type*) [AddCommGroup R] [Module A R]
local instance brfQAdd : AddCommGroup (ringHomTensorCarrier A A σ Q) := ringHomTensorAddCommGroup A A σ Q
local instance brfQMod : Module A (ringHomTensorCarrier A A σ Q) := ringHomTensorTargetModule A A σ Q
local instance brfRAdd : AddCommGroup (ringHomTensorCarrier A A σ R) := ringHomTensorAddCommGroup A A σ R
local instance brfRMod : Module A (ringHomTensorCarrier A A σ R) := ringHomTensorTargetModule A A σ R

example
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R) (f : Q →ₗ[A] R)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (q : LinearMap.range φ) :
    (breuilRangeRestriction A σ Q R φ φ' f hf q : ringHomTensorCarrier A A σ R) =
      ringHomTensorMap A A σ Q R f (q : ringHomTensorCarrier A A σ Q) :=
  breuilRangeRestriction_coe A σ Q R φ φ' f hf q
example
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R) (f : Q →ₗ[A] R)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (h : LinearMap.range φ →ₗ[A] LinearMap.range φ')
    (hh : ∀ q, (h q : ringHomTensorCarrier A A σ R) =
      ringHomTensorMap A A σ Q R f (q : ringHomTensorCarrier A A σ Q)) :
    h = breuilRangeRestriction A σ Q R φ φ' f hf :=
  breuilRangeRestriction_unique A σ Q R φ φ' f hf h hh
example
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q) :
    ∃ hi : ∀ q, ringHomTensorMap A A σ Q Q (LinearMap.id : Q →ₗ[A] Q) (φ q) = φ q,
      breuilRangeRestriction A σ Q Q φ φ LinearMap.id hi = LinearMap.id :=
  breuilRangeRestriction_identity A σ Q φ
variable (T : Type*) [AddCommGroup T] [Module A T]
local instance brfTAdd : AddCommGroup (ringHomTensorCarrier A A σ T) := ringHomTensorAddCommGroup A A σ T
local instance brfTMod : Module A (ringHomTensorCarrier A A σ T) := ringHomTensorTargetModule A A σ T

example
    (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
    (φ' : R →ₗ[A] ringHomTensorCarrier A A σ R)
    (φ'' : T →ₗ[A] ringHomTensorCarrier A A σ T)
    (f : Q →ₗ[A] R) (g : R →ₗ[A] T)
    (hf : ∀ q, ringHomTensorMap A A σ Q R f (φ q) = φ' (f q))
    (hg : ∀ r, ringHomTensorMap A A σ R T g (φ' r) = φ'' (g r)) :
    ∃ hgf : ∀ q, ringHomTensorMap A A σ Q T (g.comp f) (φ q) = φ'' ((g.comp f) q),
      breuilRangeRestriction A σ Q T φ φ'' (g.comp f) hgf =
        (breuilRangeRestriction A σ R T φ' φ'' g hg).comp
          (breuilRangeRestriction A σ Q R φ φ' f hf) :=
  breuilRangeRestriction_composition A σ Q R T φ φ' φ'' f g hf hg
end VasiuICM.Consumer
