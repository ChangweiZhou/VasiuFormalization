import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
namespace VasiuICM
variable {R L P A : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup A] [Module R A]
variable (j : L →ₗ[R] P) (hj : Function.Injective j)
  (r : P →ₗ[R] A) (hr : LinearMap.range j = LinearMap.ker r)

/-- The relative realization is derived from an injective map and its exact image. -/
def relativeKernelEquiv : L ≃ₗ[R] LinearMap.ker r :=
  (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hr)

@[simp] theorem relativeKernelEquiv_apply (x : L) :
    (relativeKernelEquiv j hj r hr x : P) = j x := rfl

@[simp] theorem relativeKernelEquiv_symm_apply (x : LinearMap.ker r) :
    j ((relativeKernelEquiv j hj r hr).symm x) = (x : P) := by
  exact congrArg (fun z : LinearMap.ker r => (z : P))
    ((relativeKernelEquiv j hj r hr).apply_symm_apply x)

include hr in
 theorem relativeKernelEquiv_reduction_zero (x : L) : r (j x) = 0 := by
  have hm : j x ∈ LinearMap.range j := ⟨x, rfl⟩
  rw [hr] at hm
  exact hm

variable (Q : Submodule R P) (F : P →+ P) (D : Q →+ P)
  (hF : ∀ x, r x = 0 → r (F x) = 0)
  (hD : ∀ q : Q, r (q : P) = 0 → r (D q) = 0)

/-- Frobenius-like data is transported only as an additive map. -/
def relativeAdditiveOperator : L →+ L :=
  (relativeKernelEquiv j hj r hr).symm.toAddMonoidHom.comp {
    toFun := fun x => ⟨F (j x), hF (j x) (relativeKernelEquiv_reduction_zero j r hr x)⟩
    map_zero' := Subtype.ext (by simp)
    map_add' := fun x y => Subtype.ext (by simp) }

/-- The relative Hodge domain is the actual inverse image Q.comap j. -/
def relativeHodgeAdditiveOperator : Q.comap j →+ L :=
  (relativeKernelEquiv j hj r hr).symm.toAddMonoidHom.comp {
    toFun := fun q => ⟨D ⟨j q, q.property⟩,
      hD ⟨j q, q.property⟩ (relativeKernelEquiv_reduction_zero j r hr q)⟩
    map_zero' := by
      apply Subtype.ext
      change D ⟨j 0, _⟩ = 0
      exact (congrArg D (Subtype.ext j.map_zero)).trans (map_zero D)
    map_add' := by
      intro x y
      apply Subtype.ext
      change D ⟨j ((x : L) + (y : L)), _⟩ = _
      exact (congrArg D (Subtype.ext (j.map_add (x : L) (y : L)))).trans
        (map_add D ⟨j x, x.property⟩ ⟨j y, y.property⟩) }

theorem relativeAdditiveOperator_readback (x : L) :
    j (relativeAdditiveOperator j hj r hr F hF x) = F (j x) := by
  exact relativeKernelEquiv_symm_apply j hj r hr _

theorem relativeHodgeAdditiveOperator_readback (q : Q.comap j) :
    j (relativeHodgeAdditiveOperator j hj r hr Q D hD q) = D ⟨j q, q.property⟩ := by
  exact relativeKernelEquiv_symm_apply j hj r hr _

/-- The actual additive differential is subtraction on the inverse-image Hodge domain. -/
theorem relativeHodgeAdditiveOperator_sub_readback (q : Q.comap j) :
    j (relativeHodgeAdditiveOperator j hj r hr Q D hD q - (q : L)) =
      D ⟨j q, q.property⟩ - j q := by
  rw [map_sub, relativeHodgeAdditiveOperator_readback]
end VasiuICM
