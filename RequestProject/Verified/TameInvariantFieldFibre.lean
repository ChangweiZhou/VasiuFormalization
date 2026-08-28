import RequestProject.Verified.TameInvariantBaseChange
import RequestProject.Verified.TameFiniteEtaleInvariantFieldBase

/-!
# Every field fibre of a tame invariant algebra is étale

Combining

* `VasiuICM.Verified.range_baseChangeMap_eq_fixed` (invariants of a tame finite action
  commute with base change), and
* `VasiuICM.Verified.etale_subalgebra_of_etale_over_field` (a subalgebra of an étale
  algebra over a field is étale)

gives the following unconditional statement over an *arbitrary* base ring `A`:

> if `B` is an étale `A`-algebra with an action of a finite group `G` by `A`-algebra
> automorphisms and `|G|` is invertible in `A`, then for every field `K` that is an
> `A`-algebra, `K ⊗[A] B^G` is étale over `K`.

Main results:

* `VasiuICM.Verified.baseChangeFixedSubalgebra` — the invariants of the base-changed
  action, as a subalgebra of `A' ⊗[A] B`;
* `VasiuICM.Verified.baseChangeEquivFixedPoints` — the comparison isomorphism
  `A' ⊗[A] B^G ≅ (A' ⊗[A] B)^G` for a tame action;
* `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field` — étaleness of every field
  fibre of the invariant algebra.

This is the fibrewise half of the finite-étale invariant statement isolated in the project
as `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` — the "standard invariant
theory" input of §7 of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`,
Proposition `prop:downward-descent`).

**Scope.** Together with the flatness and module-finiteness results of
`RequestProject/Verified/TameInvariantRetract.lean`, this leaves exactly one step to the
general package: passing from "flat, module-finite, all fibres étale" to "étale".  That
step is carried out in `RequestProject/Verified/TameInvariantEtale.lean`, which proves the
general statement `VasiuICM.Verified.etale_fixedPoints_of_tame` and discharges the
package.
-/

universe u v w t

namespace VasiuICM
namespace Verified

open Algebra
open scoped TensorProduct

section Fibre

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
variable [MulSemiringAction G B] [SMulCommClass G A B]
variable (A B G) (A' : Type t) [CommRing A'] [Algebra A A']

omit [Fintype G] in
/-- **The invariants of the base-changed action, as a subalgebra of `A' ⊗[A] B`.**

Rather than introducing a `MulSemiringAction` instance on the tensor product, the fixed
part is packaged directly as an `A'`-subalgebra.  It is the target of the comparison map
of `VasiuICM.Verified.baseChangeMap`. -/
def baseChangeFixedSubalgebra : Subalgebra A' (A' ⊗[A] B) where
  carrier := {x | ∀ g : G, baseChangeAction A' g x = x}
  mul_mem' hx hy g := by rw [map_mul, hx g, hy g]
  one_mem' g := map_one _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  algebraMap_mem' r g := AlgEquiv.commutes _ r

omit [Fintype G] in
@[simp]
theorem mem_baseChangeFixedSubalgebra {x : A' ⊗[A] B} :
    x ∈ baseChangeFixedSubalgebra A B G A' ↔ ∀ g : G, baseChangeAction A' g x = x := Iff.rfl

omit [Fintype G] in
/-- The comparison map, viewed as a map into the invariants of the base-changed action. -/
noncomputable def baseChangeMapToFixed :
    A' ⊗[A] (FixedPoints.subalgebra A B G) →ₐ[A'] baseChangeFixedSubalgebra A B G A' :=
  AlgHom.codRestrict (baseChangeMap A B G A') _ fun z g => baseChangeMap_apply_fixed A B G A' z g

/-- **The comparison isomorphism `A' ⊗[A] B^G ≅ (A' ⊗[A] B)^G` for a tame action.**

For a finite group acting on `B` by `A`-algebra automorphisms with `|G|` invertible in `A`,
and any `A`-algebra `A'`, the canonical map identifies `A' ⊗[A] B^G` with the invariants of
the base-changed action.  This is the algebra form of
`VasiuICM.Verified.range_baseChangeMap_eq_fixed`, used in the invariant-theoretic quotient
step of §7 of `Vasiu_integral_models_streamlined.tex`. -/
noncomputable def baseChangeEquivFixedPoints (hcard : IsUnit (Fintype.card G : A)) :
    A' ⊗[A] (FixedPoints.subalgebra A B G) ≃ₐ[A'] baseChangeFixedSubalgebra A B G A' := by
  refine AlgEquiv.ofBijective (baseChangeMapToFixed A B G A') ⟨?_, ?_⟩
  · intro x y hxy
    exact baseChangeMap_injective A B G A' hcard (congrArg Subtype.val hxy)
  · intro y
    have hy : (y : A' ⊗[A] B) ∈ {x | ∀ g : G, baseChangeAction A' g x = x} := y.2
    rw [← range_baseChangeMap_eq_fixed A B G A' hcard] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩

/-- **Every field fibre of the invariant algebra of a tame action on an étale algebra is
étale.**

Let `B` be an étale `A`-algebra with an action of a finite group `G` by `A`-algebra
automorphisms, with `|G|` invertible in `A`, and let `K` be any field which is an
`A`-algebra.  Then `K ⊗[A] B^G` is étale over `K`.

This is the fibrewise form of the finite-étale invariant statement isolated as
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, i.e. of the "standard invariant
theory" input of §7 of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`,
Proposition `prop:downward-descent`). -/
theorem etale_baseChange_fixedPoints_over_field
    [Algebra.Etale A B] (K : Type t) [Field K] [Algebra A K]
    (hcard : IsUnit (Fintype.card G : A)) :
    Algebra.Etale K (K ⊗[A] (FixedPoints.subalgebra A B G)) := by
  haveI : Algebra.Etale K (K ⊗[A] B) := inferInstance
  haveI : Algebra.Etale K (baseChangeFixedSubalgebra A B G K) :=
    etale_subalgebra_of_etale_over_field _
  exact Algebra.Etale.of_equiv (baseChangeEquivFixedPoints A B G K hcard).symm

end Fibre

end Verified
end VasiuICM
