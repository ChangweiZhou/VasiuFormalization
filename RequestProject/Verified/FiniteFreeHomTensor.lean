import Mathlib.LinearAlgebra.Contraction

/-!
# Canonical finite-free Hom--tensor bridge

This file formalizes the finite-free Hom--tensor identification required to turn the
source's operators `π₀`, `B`, and `B*` into tensor carriers.  The map itself is
canonical; finite bases occur only in Mathlib's proof that it is bijective.
-/

open TensorProduct

universe uR uU uV

variable (R : Type uR) (U : Type uU) (V : Type uV)
variable [CommRing R]
variable [AddCommGroup U] [Module R U]
variable [AddCommGroup V] [Module R V]

/-- **Canonical rank-one map for the source's operator-to-tensor bridge.**
It has the requested orientation `V ⊗ U* → Hom(U,V)` and sends `v ⊗ λ` to
`u ↦ λ(u) • v`. -/
noncomputable def rankOneLinearMap :
    TensorProduct R V (Module.Dual R U) →ₗ[R] (U →ₗ[R] V) :=
  (dualTensorHom R U V).comp (TensorProduct.comm R V (Module.Dual R U)).toLinearMap

/-- **Pure-tensor formula for the source's canonical rank-one map.** -/
@[simp]
theorem rankOneLinearMap_tmul (v : V) (l : Module.Dual R U) (u : U) :
    rankOneLinearMap R U V (v ⊗ₜ[R] l) u = l u • v := by
  rfl

/-- **Application formula for sums in the source's Hom--tensor bridge.** -/
@[simp]
theorem rankOneLinearMap_add_apply (x y : TensorProduct R V (Module.Dual R U)) (u : U) :
    rankOneLinearMap R U V (x + y) u =
      rankOneLinearMap R U V x u + rankOneLinearMap R U V y u := by
  simp

/-- **Scalar formula for the source's Hom--tensor bridge.** -/
@[simp]
theorem rankOneLinearMap_smul_apply (r : R)
    (x : TensorProduct R V (Module.Dual R U)) (u : U) :
    rankOneLinearMap R U V (r • x) u = r • rankOneLinearMap R U V x u := by
  simp

variable [Module.Free R U] [Module.Finite R U]

/-- **Canonical finite-free Hom--tensor equivalence needed for the source's operators.**
Its forward map is literally `rankOneLinearMap`; the chosen basis in Mathlib's
bijectivity proof does not occur in the resulting forward map. -/
noncomputable def finiteFreeHomTensorEquiv :
    TensorProduct R V (Module.Dual R U) ≃ₗ[R] (U →ₗ[R] V) :=
  (TensorProduct.comm R V (Module.Dual R U)).trans (dualTensorHomEquiv R U V)

/-- **Pure-tensor evaluation for the source's finite-free Hom--tensor equivalence.** -/
@[simp]
theorem finiteFreeHomTensorEquiv_apply_tmul
    (v : V) (l : Module.Dual R U) (u : U) :
    finiteFreeHomTensorEquiv R U V (v ⊗ₜ[R] l) u = l u • v := by
  rfl

/-- **Canonicity statement for the source's Hom--tensor equivalence.**
The underlying forward map is exactly the basis-free rank-one map. -/
@[simp]
theorem finiteFreeHomTensorEquiv_toLinearMap :
    (finiteFreeHomTensorEquiv R U V).toLinearMap = rankOneLinearMap R U V := by
  rfl

/-- **Basis-coordinate inverse formula for the source's Hom--tensor bridge.**
For a finite basis `b`, the inverse sends `f` to `∑ i, f (b i) ⊗ bᵛ i`.
This theorem is a proof formula only; the final forward map remains canonical. -/
theorem finiteFreeHomTensorEquiv_symm_apply_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R U) (f : U →ₗ[R] V) :
    (finiteFreeHomTensorEquiv R U V).symm f =
      ∑ i, f (b i) ⊗ₜ[R] b.dualBasis i := by
  apply (finiteFreeHomTensorEquiv R U V).injective
  apply LinearMap.ext
  intro u
  simp only [LinearEquiv.apply_symm_apply, finiteFreeHomTensorEquiv_apply_tmul,
    map_sum, LinearMap.sum_apply]
  simp_rw [← f.map_smul]
  rw [← map_sum]
  simp [Module.Basis.coe_dualBasis, Module.Basis.coord_apply] at *

namespace FiniteFreeHomTensorRegression

/-- **Empty-rank regression for the source's Hom--tensor bridge.** -/
noncomputable example :
    TensorProduct ℤ (Fin 0 → ℤ) (Module.Dual ℤ (Fin 0 → ℤ)) ≃ₗ[ℤ]
      ((Fin 0 → ℤ) →ₗ[ℤ] (Fin 0 → ℤ)) :=
  finiteFreeHomTensorEquiv ℤ (Fin 0 → ℤ) (Fin 0 → ℤ)

/-- **Unequal-universe regression for the source's Hom--tensor bridge.** -/
noncomputable example {R : Type uR} {U : Type uU} {V : Type uV} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [Module.Free R U] [Module.Finite R U]
    [Module.Free R V] [Module.Finite R V] :
    TensorProduct R V (Module.Dual R U) ≃ₗ[R] (U →ₗ[R] V) :=
  finiteFreeHomTensorEquiv R U V

end FiniteFreeHomTensorRegression
