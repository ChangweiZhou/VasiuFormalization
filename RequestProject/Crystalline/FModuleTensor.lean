import RequestProject.Crystalline.FVModule

/-!
# `F`-modules, tensor products and duals of crystalline realizations

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2 and §5.3: Vasiu's Hodge tensors are elements of tensor products
  `T(M) = ⊗ M ⊗ M^*` of the crystalline realization `M`, and the Frobenius acts
  on them diagonally.  For the tensor construction to make sense one only needs
  the `σ`-linear Frobenius, not the Verschiebung: a tensor product of two
  `F`-`V` modules satisfies `F V = p²`, not `p`, so the correct ambient notion
  is the `F`-module.

## Content (round instruction §9)

* `Va3.Dieudonne.FModule` — a `Λ`-module with a `σ`-semilinear Frobenius.
* `Va3.Dieudonne.FVModule.toFModule` — the underlying `F`-module of an `F`-`V`
  module, in particular of the candidate module of an actual `p`-divisible
  group.
* `Va3.Dieudonne.FModule.tensor` — the actual tensor product of `F`-modules,
  with `F (m ⊗ n) = F m ⊗ F n`, **proved** to be `σ`-semilinear.
* `Va3.Dieudonne.FModule.tensorPow` — tensor powers, so that "tensor powers and
  duals of the crystalline realization" are meaningful.

Together with `Va3.Dieudonne.FVModule.dual` (in `FVModule.lean`) and
`Va3.Dieudonne.homWittCandidateMap` (functoriality, in
`HomWittCandidateModule.lean`), this is the minimum functoriality that §9
of the round instructions asks for.  No claim about Hodge tensors themselves is
made here.
-/

universe u v

open TensorProduct

namespace Va3
namespace Dieudonne

/-- **An `F`-module over `(Λ, σ)`**: an actual `Λ`-module with an actual
`σ`-semilinear additive endomorphism `F`.  This is the ambient notion in which
tensor products of crystalline realizations live. -/
structure FModule (Λ : Type u) [CommRing Λ] (sigma : Λ →+* Λ) where
  /-- The underlying `Λ`-module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [isModule : Module Λ carrier]
  /-- The `σ`-semilinear Frobenius. -/
  F : carrier →+ carrier
  /-- Semilinearity of `F`. -/
  F_semilinear : ∀ (a : Λ) (m : carrier), F (a • m) = sigma a • F m

attribute [instance] FModule.addCommGroup FModule.isModule

namespace FVModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- The underlying `F`-module of an `F`-`V` module: forget the Verschiebung.
Applied to the candidate module of an actual `p`-divisible group this is the
`F`-module on which tensors are formed. -/
def toFModule (M : FVModule.{u, v} Λ sigma p) : FModule.{u, v} Λ (sigma : Λ →+* Λ) where
  carrier := M.carrier
  F := M.F
  F_semilinear := M.F_semilinear

end FVModule

namespace FModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ →+* Λ}

/-- The Frobenius of the tensor product, `m ⊗ n ↦ F m ⊗ F n`.  It is well
defined because the assignment is `Λ`-balanced: `F (a • m) ⊗ F n
= (σ a • F m) ⊗ F n = F m ⊗ (σ a • F n) = F m ⊗ F (a • n)`. -/
def tensorF (M N : FModule.{u, v} Λ sigma) :
    TensorProduct Λ M.carrier N.carrier →+ TensorProduct Λ M.carrier N.carrier :=
  TensorProduct.liftAddHom
    { toFun := fun m =>
        { toFun := fun n => M.F m ⊗ₜ[Λ] N.F n
          map_zero' := by simp
          map_add' := fun n n' => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        ext n
        simp
      map_add' := fun m m' => by
        ext n
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add]
        rw [TensorProduct.add_tmul] }
    (fun a m n => by
      show M.F (a • m) ⊗ₜ[Λ] N.F n = M.F m ⊗ₜ[Λ] N.F (a • n)
      rw [M.F_semilinear, N.F_semilinear, TensorProduct.smul_tmul])

@[simp] theorem tensorF_tmul (M N : FModule.{u, v} Λ sigma) (m : M.carrier) (n : N.carrier) :
    tensorF M N (m ⊗ₜ[Λ] n) = M.F m ⊗ₜ[Λ] N.F n := rfl

/-- **The tensor product of two `F`-modules**, with the diagonal Frobenius.
Semilinearity of the Frobenius is proved by induction on tensors. -/
def tensor (M N : FModule.{u, v} Λ sigma) : FModule.{u, v} Λ sigma where
  carrier := TensorProduct Λ M.carrier N.carrier
  F := tensorF M N
  F_semilinear a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      rw [TensorProduct.smul_tmul', tensorF_tmul, tensorF_tmul, M.F_semilinear,
        TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- **Tensor powers** of an `F`-module. -/
def tensorPow (M : FModule.{u, v} Λ sigma) : ℕ → FModule.{u, v} Λ sigma
  | 0 => { carrier := PUnit, F := 0, F_semilinear := fun _ _ => rfl }
  | (n + 1) => tensor M (tensorPow M n)

end FModule

end Dieudonne
end Va3
