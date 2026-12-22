import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.Coset.Defs

/-! The literal fixed-point algebra of right translation on a split product is
its coset function algebra. No normality, freeness or quotient hypothesis is used.
This is the split algebra calculation for a subgroup of an actual finite torsor;
base change to this split algebra is a separate obligation. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (A Γ : Type*) [CommRing A] [Group Γ] (H : Subgroup Γ)

def rightTranslationSubgroupAction : MulSemiringAction H (Γ → A) where
  smul h f g := f (g * (h : Γ))
  one_smul f := by funext g; exact congrArg f (mul_one g)
  mul_smul h k f := by funext g; exact congrArg f (mul_assoc g (h : Γ) (k : Γ)).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

local instance : MulSemiringAction H (Γ → A) := rightTranslationSubgroupAction A Γ H
local instance : SMulCommClass H A (Γ → A) := ⟨fun _ _ _ => rfl⟩

/-- The native invariant subalgebra, retaining the original pointwise scalar action. -/
abbrev rightTranslationInvariants := FixedPoints.subalgebra A (Γ → A) H

def cosetFunctionToInvariants : (Γ ⧸ H → A) →ₐ[A] rightTranslationInvariants A Γ H where
  toFun f := ⟨fun g => f (QuotientGroup.mk g), by
    intro h
    funext g
    change f (QuotientGroup.mk (g * (h : Γ))) = f (QuotientGroup.mk g)
    rw [QuotientGroup.mk_mul_of_mem g h.property]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem cosetFunctionToInvariants_bijective :
    Function.Bijective (cosetFunctionToInvariants A Γ H) := by
  constructor
  · intro f k h
    funext q
    induction q using Quotient.inductionOn with
    | _ g => exact congrArg (fun v : rightTranslationInvariants A Γ H => v.val g) h
  · intro f
    let F : Γ ⧸ H → A := Quotient.lift f.val (by
      intro g k h
      have hh : g⁻¹ * k ∈ H := (QuotientGroup.leftRel_apply).mp h
      have he := congrFun (f.property (⟨g⁻¹ * k, hh⟩ : H)) g
      change f.val (g * (g⁻¹ * k)) = f.val g at he
      simpa only [mul_inv_cancel_left] using! he.symm)
    refine ⟨F, ?_⟩
    apply Subtype.ext
    funext g
    rfl

/-- Actual algebra equivalence with the coset-indexed split algebra. -/
def rightTranslationInvariantProductEquiv :
    (Γ ⧸ H → A) ≃ₐ[A] rightTranslationInvariants A Γ H :=
  AlgEquiv.ofBijective (cosetFunctionToInvariants A Γ H)
    (cosetFunctionToInvariants_bijective A Γ H)

@[simp] theorem rightTranslationInvariantProductEquiv_apply
    (f : Γ ⧸ H → A) (g : Γ) :
    (rightTranslationInvariantProductEquiv A Γ H f).val g = f (QuotientGroup.mk g) := rfl

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.rightTranslationInvariantProductEquiv
#print axioms VasiuICM.FiniteGroupQuotient.rightTranslationInvariantProductEquiv_apply
