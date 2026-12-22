import Mathlib
import RequestProject.Conditional.TameFiniteEtaleInvariant

/-!
# The Reynolds retraction and its consequences for tame invariants

`RequestProject/Conditional/TameFiniteEtaleInvariant.lean` isolates, as the named
hypothesis `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, the statement that the
invariant subalgebra `B^G` of a finite étale algebra `B` is étale over the base whenever
`|G|` is invertible there.  It is the "standard invariant theory" input of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`).

This file proves, over an *arbitrary* commutative base ring, the two module-theoretic
halves of that statement that follow from tameness alone, via the classical Reynolds
operator `b ↦ |G|⁻¹ ∑_{g ∈ G} g · b`:

* `VasiuICM.Verified.reynolds` — the Reynolds operator as an `A`-linear retraction
  `B → B^G` of the inclusion (`VasiuICM.Verified.reynolds_comp_val`), so `B^G` is an
  `A`-module direct summand of `B`;
* `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card` — if `B` is `A`-flat (in
  particular if `B` is étale over `A`) then `B^G` is `A`-flat;
* `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card` — if `B` is a finite `A`-module
  then so is `B^G`.

Each result is also given in the `G →* (B ≃ₐ[A] B)` form in which the project's package
phrases the action.

**Scope.** The remaining half of the package — formal unramifiedness of `B^G`, hence
étaleness — is *not* proved here and remains an unproved hypothesis of the project; over a
field base it is proved in `RequestProject/Verified/TameFiniteEtaleInvariantFieldBase.lean`.
-/

universe u v w

namespace VasiuICM
namespace Verified

open Algebra

section Reynolds

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
variable [MulSemiringAction G B] [SMulCommClass G A B]

/-- The `G`-average `∑_{g ∈ G} g · b` is `G`-invariant.

Auxiliary step for the Reynolds retraction used in the invariant-theoretic quotient step
of §7 of `Vasiu_integral_models_streamlined.tex`. -/
theorem smul_sum_smul_eq (h : G) (b : B) : h • ∑ g : G, g • b = ∑ g : G, g • b := by
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • b)]
  simp [mul_smul]

/-- The `G`-average is `A`-linear in the sense that scalars pull out of the sum. -/
theorem sum_smul_smul (a : A) (x : B) : (∑ g : G, g • (a • x)) = a • ∑ g : G, g • x := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => smul_comm g a x

variable (A B G)

/-- **The Reynolds operator of a tame finite group action.**

For a finite group `G` acting on `B` by `A`-algebra automorphisms with a chosen inverse
`u` of `Fintype.card G` in `A`, the map `b ↦ u * ∑_{g ∈ G} g · b` is an `A`-linear map
from `B` onto the invariant subalgebra `B^G`.

This is the averaging operator behind the "standard invariant theory" step of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`). -/
def reynolds (u : A) : B →ₗ[A] FixedPoints.subalgebra A B G where
  toFun b := ⟨u • ∑ g : G, g • b, by
    intro h
    rw [smul_comm, smul_sum_smul_eq]⟩
  map_add' x y := by
    apply Subtype.ext
    show u • ∑ g : G, g • (x + y) = u • (∑ g : G, g • x) + u • ∑ g : G, g • y
    simp only [smul_add]
    rw [← smul_add, ← Finset.sum_add_distrib]
  map_smul' a x := by
    apply Subtype.ext
    show u • ∑ g : G, g • (a • x) = a • u • ∑ g : G, g • x
    rw [sum_smul_smul, smul_comm]

/-- **The Reynolds operator is a retraction of the inclusion `B^G ↪ B`.**

If `u * |G| = 1` in `A`, the Reynolds operator restricts to the identity on the invariant
subalgebra, exhibiting `B^G` as an `A`-module direct summand of `B`. -/
theorem reynolds_comp_val (u : A) (hu : u * (Fintype.card G : A) = 1) :
    (reynolds A B G u) ∘ₗ (FixedPoints.subalgebra A B G).val.toLinearMap = LinearMap.id := by
  ext x
  have hx : ∀ g : G, g • (x : B) = (x : B) := x.2
  show u • ∑ g : G, g • (x : B) = (x : B)
  have hsum : ∑ g : G, g • (x : B) = (Fintype.card G : A) • (x : B) := by
    rw [Finset.sum_congr rfl (fun g _ => hx g)]
    simp [Finset.card_univ, ← Nat.cast_smul_eq_nsmul A]
  rw [hsum, smul_smul, hu, one_smul]

/-- **The Reynolds operator is surjective onto the invariants.** -/
theorem reynolds_surjective (u : A) (hu : u * (Fintype.card G : A) = 1) :
    Function.Surjective (reynolds A B G u) := fun x => by
  refine ⟨(x : B), ?_⟩
  simpa using! LinearMap.congr_fun (reynolds_comp_val A B G u hu) x

/-- **Flatness of the invariants of a tame finite group action.**

Over an arbitrary commutative base ring `A`, if `B` is `A`-flat, a finite group `G` acts
on `B` by `A`-algebra automorphisms and `|G|` is invertible in `A`, then the invariant
subalgebra `B^G` is `A`-flat.

This is the flatness half of the finite-étale invariant statement isolated as
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` (§7 of
`Vasiu_integral_models_streamlined.tex`): `B^G` is an `A`-module direct summand of `B` by
the Reynolds retraction, and a direct summand of a flat module is flat. -/
theorem flat_fixedPoints_of_isUnit_card [Module.Flat A B]
    (hcard : IsUnit (Fintype.card G : A)) :
    Module.Flat A (FixedPoints.subalgebra A B G) := by
  obtain ⟨u, hu⟩ := hcard
  refine Module.Flat.of_retract (FixedPoints.subalgebra A B G).val.toLinearMap
    (reynolds A B G ((u⁻¹ : Aˣ) : A)) ?_
  refine reynolds_comp_val A B G _ ?_
  rw [← hu]
  simp

/-- **Module-finiteness of the invariants of a tame finite group action.**

If `B` is a finite `A`-module, a finite group `G` acts on `B` by `A`-algebra automorphisms
and `|G|` is invertible in `A`, then `B^G` is a finite `A`-module, being the image of `B`
under the Reynolds retraction.

This is the finiteness half of the invariant statement of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`). -/
theorem finite_fixedPoints_of_isUnit_card [Module.Finite A B]
    (hcard : IsUnit (Fintype.card G : A)) :
    Module.Finite A (FixedPoints.subalgebra A B G) := by
  obtain ⟨u, hu⟩ := hcard
  refine Module.Finite.of_surjective (reynolds A B G ((u⁻¹ : Aˣ) : A)) ?_
  refine reynolds_surjective A B G _ ?_
  rw [← hu]
  simp

end Reynolds

section PackageForm

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]

/-- **Flatness of the invariants, in the action form used by the project's package.**

The hypothesis shape matches `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`: the
action is given by a group homomorphism `rho : G →* (B ≃ₐ[A] B)` and tameness by
`IsUnit (Fintype.card G : A)`.  The conclusion is the flatness half of the package's
`fixed_etale`. -/
theorem flat_fixedPoints_of_hom (rho : G →* (B ≃ₐ[A] B)) [Module.Flat A B]
    (hcard : IsUnit (Fintype.card G : A)) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
    Module.Flat A (FixedPoints.subalgebra A B G) := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
  letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
  exact flat_fixedPoints_of_isUnit_card A B G hcard

/-- **Module-finiteness of the invariants, in the action form used by the project's
package.**

The hypothesis shape matches `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`; the
conclusion is the finiteness half of the package's `fixed_etale`. -/
theorem finite_fixedPoints_of_hom (rho : G →* (B ≃ₐ[A] B)) [Module.Finite A B]
    (hcard : IsUnit (Fintype.card G : A)) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
    Module.Finite A (FixedPoints.subalgebra A B G) := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
  letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
  exact finite_fixedPoints_of_isUnit_card A B G hcard

end PackageForm

end Verified
end VasiuICM
