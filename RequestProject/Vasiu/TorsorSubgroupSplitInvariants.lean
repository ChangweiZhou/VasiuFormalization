import RequestProject.Concrete.FiniteGroupQuotientTorsor
import RequestProject.Vasiu.FlatTensorInvariantAlgebra
import RequestProject.Vasiu.RightTranslationSubgroupInvariantProduct
import Mathlib.Algebra.Ring.Action.Subobjects

/-! Actual subgroup invariants after a faithfully flat torsor splitting.
The canonical tensor torsor map is used, not an arbitrary split equivalence.
No normality of the subgroup is required. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

def torsorMapLeft : A ⊗[R] A →ₐ[A] (Γ → A) where
  toRingHom := (torsorMap R A Γ).toRingHom
  commutes' a := by
    funext c
    change a * c • (1 : A) = a
    rw [smul_one, mul_one]

def torsorLeftAlgEquiv (ht : Function.Bijective (torsorMap R A Γ)) :
    A ⊗[R] A ≃ₐ[A] (Γ → A) := AlgEquiv.ofBijective (torsorMapLeft R A Γ) ht

variable (H : Subgroup Γ)
local instance : SMul H A := ⟨fun h a => (h : Γ) • a⟩
local instance : SMulCommClass H R A :=
  ⟨fun h r a => smul_comm (h : Γ) r a⟩
local instance : MulSemiringAction H (A ⊗[R] A) := tensorInvariantAction R A A H
local instance : SMul H (A ⊗[R] A) :=
  ⟨fun h x => tensorInvariantActionMap R A A H h x⟩
local instance : SMulCommClass H A (A ⊗[R] A) := tensorInvariantSMulCommClass R A A H
local instance : MulSemiringAction H (Γ → A) := rightTranslationSubgroupAction A Γ H
local instance : SMul H (Γ → A) := ⟨fun h f g => f (g * (h : Γ))⟩
local instance : SMulCommClass H A (Γ → A) := ⟨fun _ _ _ => rfl⟩

theorem torsorLeftAlgEquiv_subgroup_equivariant
    (ht : Function.Bijective (torsorMap R A Γ)) (h : H) (x : A ⊗[R] A) :
    torsorLeftAlgEquiv R A Γ ht (h • x) = h • torsorLeftAlgEquiv R A Γ ht x := by
  induction x using TensorProduct.induction_on with
  | zero =>
      funext c
      change torsorMapLeft R A Γ (tensorInvariantActionMap R A A H h 0) c =
        torsorMapLeft R A Γ 0 (c * (h : Γ))
      rw [map_zero, map_zero]
      rfl
  | tmul a b =>
      funext c
      change a * ((c : Γ) • ((h : Γ) • b)) = a * ((c * (h : Γ)) • b)
      rw [mul_smul]
  | add x y hx hy =>
      funext c
      change torsorMapLeft R A Γ (tensorInvariantActionMap R A A H h (x+y)) c =
        torsorMapLeft R A Γ (x+y) (c * (h : Γ))
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (fun a b : A => a+b) (congrFun hx c) (congrFun hy c)

/-- Fixed points of the canonical split torsor are literal coset-constant functions. -/
def torsorSplitFixedAlgEquiv (ht : Function.Bijective (torsorMap R A Γ)) :
    FixedPoints.subalgebra A (A ⊗[R] A) H ≃ₐ[A] rightTranslationInvariants A Γ H where
  toFun x := ⟨torsorLeftAlgEquiv R A Γ ht x.val, by
    intro h
    rw [← torsorLeftAlgEquiv_subgroup_equivariant R A Γ H ht h x.val, x.property h]⟩
  invFun y := ⟨(torsorLeftAlgEquiv R A Γ ht).symm y.val, by
    intro h
    apply (torsorLeftAlgEquiv R A Γ ht).injective
    rw [torsorLeftAlgEquiv_subgroup_equivariant R A Γ H ht h,
      AlgEquiv.apply_symm_apply, y.property h]⟩
  left_inv x := by apply Subtype.ext; exact (torsorLeftAlgEquiv R A Γ ht).symm_apply_apply x.val
  right_inv y := by apply Subtype.ext; exact (torsorLeftAlgEquiv R A Γ ht).apply_symm_apply y.val
  map_mul' x y := by apply Subtype.ext; exact (torsorLeftAlgEquiv R A Γ ht).map_mul x.val y.val
  map_add' x y := by apply Subtype.ext; exact (torsorLeftAlgEquiv R A Γ ht).map_add x.val y.val
  -- Mathlib Dec 2026: algebra equivalences record scalar compatibility instead of `commutes'`.
  map_smul' r x := by apply Subtype.ext; exact map_smul (torsorLeftAlgEquiv R A Γ ht) r x.val

variable [Fintype H] [DecidableEq H] [Module.Flat R A]

/-- The actual invariant algebra becomes a coset-indexed split algebra under
base change along the original torsor algebra. -/
def torsorSubgroupInvariantBaseChangeEquiv
    (ht : Function.Bijective (torsorMap R A Γ)) :
    A ⊗[R] (FixedPoints.subalgebra R A H) ≃ₐ[A] (Γ ⧸ H → A) :=
  (flatTensorInvariantAlgEquiv R A A H).trans
    ((torsorSplitFixedAlgEquiv R A Γ H ht).trans
      (rightTranslationInvariantProductEquiv A Γ H).symm)

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorLeftAlgEquiv_subgroup_equivariant
#print axioms VasiuICM.FiniteGroupQuotient.torsorSplitFixedAlgEquiv
#print axioms VasiuICM.FiniteGroupQuotient.torsorSubgroupInvariantBaseChangeEquiv
