import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.NormCast

/-!
# The group of symplectic similitudes `GSp(W, ψ)`

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(arXiv `math/0307098`), §5.8.3, considers an injective map

```text
f : (G, X) ↪ (GSp(W, ψ), S)
```

of Shimura pairs.  The Shimura pair itself is out of reach of the current
library, but its **group** is not: `GSp(W, ψ)` is the group of `K`-linear
automorphisms of `W` that rescale `ψ` by a unit.  This module defines it, so
that the good-lattice blueprint can speak about an actual embedding into an
actual similitude group instead of an abstract caller-chosen group.

## What is, and what is not, Vasiu's `GSp(W, ψ)`

The definitions of this module are **general algebra**: `similitudeGroup b` is
the similitude group of an *arbitrary* bilinear form `b` over an arbitrary
commutative ring, and nothing here requires `b` to be alternating, perfect, or
defined over `ℚ`.  Nothing in this module may therefore be quoted as "this is
`GSp(W, ψ)` of Vasiu §5.8.3".

The source-facing object is the specialisation

```text
similitudeGroup S.psi   for   S : VasiuICM.SymplecticSpaceContext p hp
```

where `S` is a *rational symplectic space* in the sense of Vasiu §2.1: `S.W` is
a finite-dimensional `ℚ`-vector space and `S.psi` is a perfect alternating form
on it.  Only for such an `S` is `similitudeGroup S.psi` Vasiu's `GSp(W, ψ)`.
The distinction is:

```text
generic   : similitudeGroup b        — general algebra, this module;
source    : similitudeGroup S.psi    — Vasiu's GSp(W,ψ), a rational symplectic
                                       space carried by SymplecticSpaceContext
                                       (RequestProject/Concrete/GoodLattice.lean).
```

## Contents

* `VasiuICM.IsSimilitudeWithFactor` and `VasiuICM.IsSimilitude`;
* `VasiuICM.similitudeGroup ψ` — the subgroup `GSp(W, ψ) ≤ W ≃ₗ[K] W`;
* the direct-sum construction: two similitudes **with a common factor** give a
  similitude of the direct sum form.  This is the algebraic content of the
  Segre embedding of a Hodge quasi-product (Vasiu §4.3.17, used in §6.5.1):
  the quasi-product group is exactly the locus where the two similitude
  characters agree.
-/

namespace VasiuICM

universe u

variable {K W W₁ W₂ : Type*} [CommRing K]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]

/-- `g` rescales the form `ψ` by the unit `c`. -/
def IsSimilitudeWithFactor (psi : LinearMap.BilinForm K W) (g : W ≃ₗ[K] W) (c : Kˣ) : Prop :=
  ∀ x y, psi (g x) (g y) = (c : K) * psi x y

/-- `g` is a symplectic similitude of `ψ`: it rescales `ψ` by some unit. -/
def IsSimilitude (psi : LinearMap.BilinForm K W) (g : W ≃ₗ[K] W) : Prop :=
  ∃ c : Kˣ, IsSimilitudeWithFactor psi g c

/-- The group of similitudes of a bilinear form `psi`, as a subgroup of the
automorphism group of `W`.

This is **general algebra** for an arbitrary bilinear form.  It underlies the
target `GSp(W, ψ)` of Vasiu `math/0307098` §5.8.3 *only* when it is applied to
the perfect alternating form of a rational symplectic space, i.e. to `S.psi`
for `S : VasiuICM.SymplecticSpaceContext p hp`; see the module documentation. -/
def similitudeGroup (psi : LinearMap.BilinForm K W) : Subgroup (W ≃ₗ[K] W) where
  carrier := {g | IsSimilitude psi g}
  one_mem' := ⟨1, fun x y => by simp⟩
  mul_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca * cb, fun x y => ?_⟩
    have : ((a * b : W ≃ₗ[K] W)) = b.trans a := rfl
    simp only [this, LinearEquiv.trans_apply]
    rw [ha (b x) (b y), hb x y]
    push_cast
    ring
  inv_mem' := by
    rintro a ⟨c, ha⟩
    refine ⟨c⁻¹, fun x y => ?_⟩
    have hx : a (a.symm x) = x := a.apply_symm_apply x
    have hy : a (a.symm y) = y := a.apply_symm_apply y
    have hinv : ((a⁻¹ : W ≃ₗ[K] W)) = a.symm := rfl
    have := ha (a.symm x) (a.symm y)
    rw [hx, hy] at this
    rw [hinv, this, ← mul_assoc, Units.inv_mul, one_mul]

@[simp] theorem mem_similitudeGroup_iff (psi : LinearMap.BilinForm K W) (g : W ≃ₗ[K] W) :
    g ∈ similitudeGroup psi ↔ IsSimilitude psi g := Iff.rfl

/-- The direct sum `ψ₁ ⊕ ψ₂` of two bilinear forms, on `W₁ × W₂`. -/
def directSumBilin (psi₁ : LinearMap.BilinForm K W₁) (psi₂ : LinearMap.BilinForm K W₂) :
    LinearMap.BilinForm K (W₁ × W₂) :=
  (psi₁.compl₁₂ (LinearMap.fst K W₁ W₂) (LinearMap.fst K W₁ W₂)) +
    (psi₂.compl₁₂ (LinearMap.snd K W₁ W₂) (LinearMap.snd K W₁ W₂))

@[simp] theorem directSumBilin_apply (psi₁ : LinearMap.BilinForm K W₁)
    (psi₂ : LinearMap.BilinForm K W₂) (x y : W₁ × W₂) :
    directSumBilin psi₁ psi₂ x y = psi₁ x.1 y.1 + psi₂ x.2 y.2 := rfl

/-- A direct sum of alternating forms is alternating. -/
theorem directSumBilin_isAlt {psi₁ : LinearMap.BilinForm K W₁}
    {psi₂ : LinearMap.BilinForm K W₂}
    (h₁ : ∀ x, psi₁ x x = 0) (h₂ : ∀ x, psi₂ x x = 0) (x : W₁ × W₂) :
    directSumBilin psi₁ psi₂ x x = 0 := by
  simp [h₁, h₂]

/-- **Segre / Hodge quasi-product step.**  Two similitudes *with the same
factor* assemble into a similitude of the direct sum form.  The common factor
is exactly the condition defining Vasiu's Hodge quasi-product group, the fibre
product of the two groups over the similitude character. -/
theorem isSimilitudeWithFactor_prod {psi₁ : LinearMap.BilinForm K W₁}
    {psi₂ : LinearMap.BilinForm K W₂} {g₁ : W₁ ≃ₗ[K] W₁} {g₂ : W₂ ≃ₗ[K] W₂} {c : Kˣ}
    (h₁ : IsSimilitudeWithFactor psi₁ g₁ c) (h₂ : IsSimilitudeWithFactor psi₂ g₂ c) :
    IsSimilitudeWithFactor (directSumBilin psi₁ psi₂) (g₁.prodCongr g₂) c := by
  intro x y
  simp only [directSumBilin_apply, LinearEquiv.prodCongr_apply]
  rw [h₁ x.1 y.1, h₂ x.2 y.2]
  ring

end VasiuICM

#print axioms VasiuICM.similitudeGroup
#print axioms VasiuICM.directSumBilin_isAlt
#print axioms VasiuICM.isSimilitudeWithFactor_prod
