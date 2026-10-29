import RequestProject.Vasiu.AdjointComplexPointLifting
import Mathlib.Data.Setoid.Basic

/-! The actual algebraic deck-orbit quotient of complex-valued cover points.
No identification with a PGL2 double quotient or analytic quotient is made. -/
noncomputable section
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeQuotientAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeQuotientAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeQuotientAffineSelfModule.toDistribMulAction

def complexDeckSetoid : Setoid (CoordinateRing →ₐ[ℚ] ℂ) where
  r h g := h=g ∨ h=g.comp sigmaAlg
  iseqv := {
    refl := fun h => Or.inl rfl
    symm := fun h => (complexPointRestriction_eq_iff_deck _ _).mp
      ((complexPointRestriction_eq_iff_deck _ _).mpr h).symm
    trans := fun h k => (complexPointRestriction_eq_iff_deck _ _).mp
      (((complexPointRestriction_eq_iff_deck _ _).mpr h).trans
        ((complexPointRestriction_eq_iff_deck _ _).mpr k)) }

def complexDeckQuotientEquiv : Quotient complexDeckSetoid ≃ (adjointSubalgebra →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective
    (Quotient.lift complexPointRestriction (fun _ _ h => (complexPointRestriction_eq_iff_deck _ _).mpr h))
    ⟨by
      intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro h g he
      exact Quotient.sound ((complexPointRestriction_eq_iff_deck _ _).mp he),
     by
      intro f
      obtain ⟨h,hh⟩ := complexPointRestriction_surjective f
      exact ⟨Quotient.mk _ h,hh⟩⟩

@[simp] theorem complexDeckQuotientEquiv_mk (h : CoordinateRing →ₐ[ℚ] ℂ) :
    complexDeckQuotientEquiv (Quotient.mk _ h) = h.comp adjointSubalgebra.val := rfl

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexDeckSetoid
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexDeckQuotientEquiv
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexDeckQuotientEquiv_mk
