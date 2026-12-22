import Mathlib
import RequestProject.Conditional.TameFiniteEtaleInvariant

/-!
# Invariants of a finite étale algebra over a field base

`RequestProject/Conditional/TameFiniteEtaleInvariant.lean` isolates, as the named
hypothesis `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, the standard
finite-étale quotient statement used in the finite-group tower argument of §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient` and Proposition
`prop:downward-descent`, where "standard invariant theory" produces the quotient of a
finite étale cover by a finite group):

> if `B` is a finite étale `A`-algebra with an action of a finite group `G` by
> `A`-algebra automorphisms and `|G|` is invertible in `A`, then `B^G` is étale over `A`.

This file proves that statement **over a field base**, in a form that is stronger than
the package in three ways:

* no tameness hypothesis is needed — `|G|` need not be invertible in the base field;
* no module-finiteness hypothesis is needed — it is automatic for an étale algebra over
  a field;
* the group action plays no role at all: *every* subalgebra of an étale algebra over a
  field is étale.

Main results:

* `VasiuICM.Verified.isSeparable_quotient_of_subalgebra_of_etale` — for a subalgebra `C`
  of an étale `K`-algebra `A` and a maximal ideal `m` of `C`, the residue field `C ⧸ m`
  is a separable extension of `K`;
* `VasiuICM.Verified.etale_subalgebra_of_etale_over_field` — every `K`-subalgebra of an
  étale `K`-algebra is étale over `K`;
* `VasiuICM.Verified.etale_fixedPoints_of_etale_over_field` — the field-base form of the
  package's `fixed_etale`, for an arbitrary finite group action.

The proof is the classical one.  An étale algebra over a field is finite, reduced and
Artinian, so a subalgebra `C` is again finite, reduced and Artinian and therefore a finite
product of its residue fields `C ⧸ m`.  Each such residue field embeds into a residue
field `A ⧸ Q` of `A` at a maximal ideal lying over `m` (`A` is integral over `C`), and
`A ⧸ Q` is separable over `K` because it is an unramified, essentially finite type field
extension.  Separability descends along the injection, and a finite product of finite
separable field extensions is étale.

**Scope.** The general-base package remains an unproved hypothesis in the project: over a
general base a subalgebra of an étale algebra need *not* be étale (two affine lines glued
at a point inside `A¹ ⊔ A¹`), and the true general statement genuinely uses tameness and
the étale-local structure theory that the pinned Mathlib does not provide.
-/

universe u v w

namespace VasiuICM
namespace Verified

open Algebra

/-- **Residue fields of a subalgebra of an étale algebra over a field are separable.**

Let `K` be a field, `A` an étale `K`-algebra and `C` a `K`-subalgebra of `A`.  For every
maximal ideal `m` of `C`, the residue field `C ⧸ m` is a separable extension of `K`.

This is the local input to the field-base case of the finite-étale invariant statement
isolated as `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, used in the
finite-group quotient steps of §7 of `Vasiu_integral_models_streamlined.tex`
(Lemma `lem:free-quotient`, Proposition `prop:downward-descent`). -/
theorem isSeparable_quotient_of_subalgebra_of_etale
    {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A] [Algebra.Etale K A]
    (C : Subalgebra K A) (m : Ideal C) [m.IsMaximal] :
    Algebra.IsSeparable K (C ⧸ m) := by
  haveI : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  haveI : Module.Finite C A := Module.Finite.of_restrictScalars_finite K C A
  haveI : Algebra.IsIntegral C A := Algebra.IsIntegral.of_finite C A
  have hker : RingHom.ker (algebraMap C A) ≤ m := by
    intro x hx
    have hx0 : (x : A) = 0 := hx
    have hx1 : x = 0 := Subtype.ext hx0
    simp [hx1]
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) m hker
  haveI : Q.IsMaximal := hQ
  letI : Field (A ⧸ Q) := Ideal.Quotient.field Q
  haveI : Module.Finite K (A ⧸ Q) :=
    Module.Finite.of_surjective ((Algebra.linearMap A (A ⧸ Q)).restrictScalars K)
      Ideal.Quotient.mk_surjective
  haveI : Algebra.EssFiniteType K (A ⧸ Q) := inferInstance
  haveI : Algebra.IsSeparable K (A ⧸ Q) := Algebra.FormallyUnramified.isSeparable K (A ⧸ Q)
  have hle : m ≤ Ideal.comap C.val Q := by
    rw [show Ideal.comap C.val Q = Ideal.comap (algebraMap C A) Q from rfl, ← hQc]
  set f : (C ⧸ m) →ₐ[K] (A ⧸ Q) := Ideal.quotientMapₐ Q C.val hle with hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : (C.val c) ∈ Q := by
      simpa [hf, Ideal.quotientMapₐ, Ideal.quotientMap, Ideal.Quotient.eq_zero_iff_mem] using! hx
    have hc : c ∈ m := by rw [← hQc]; exact hmem
    simpa [Ideal.Quotient.eq_zero_iff_mem] using! hc
  constructor
  intro x
  have hsep : IsSeparable K (f x) := Algebra.IsSeparable.isSeparable K (f x)
  rwa [IsSeparable, minpoly.algHom_eq f hinj x] at hsep

/-- **Every subalgebra of an étale algebra over a field is étale.**

Let `K` be a field and `A` an étale `K`-algebra.  Then every `K`-subalgebra `C` of `A` is
étale over `K`.

This is the field-base case of the finite-étale quotient statement isolated as
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage` (§7 of
`Vasiu_integral_models_streamlined.tex`, Lemma `lem:free-quotient` and Proposition
`prop:downward-descent`): over a field base neither the group action nor the tameness
hypothesis `IsUnit (|G| : A)` of the package is needed. -/
theorem etale_subalgebra_of_etale_over_field
    {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A] [Algebra.Etale K A]
    (C : Subalgebra K A) : Algebra.Etale K C := by
  haveI : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  haveI : FiniteDimensional K A := inferInstance
  haveI : Module.Finite K C := inferInstance
  haveI : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  haveI : IsReduced C := isReduced_of_injective C.subtype Subtype.val_injective
  haveI : IsArtinianRing C := IsArtinianRing.of_finite K C
  refine (Algebra.Etale.iff_exists_algEquiv_prod K C).mpr
    ⟨MaximalSpectrum C, inferInstance, fun i => C ⧸ i.asIdeal,
      fun i => IsArtinianRing.fieldOfSubtypeIsMaximal C i, fun _ => inferInstance,
      (IsArtinianRing.equivPi C).restrictScalars K, fun i => ⟨?_, ?_⟩⟩
  · exact Module.Finite.of_surjective
      ((Algebra.linearMap C (C ⧸ i.asIdeal)).restrictScalars K) Ideal.Quotient.mk_surjective
  · haveI := i.isMaximal
    exact isSeparable_quotient_of_subalgebra_of_etale C i.asIdeal

/-- **Field-base form of the invariant-algebra statement of
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`.**

For a finite group `G` acting by `K`-algebra automorphisms on an étale algebra `B` over a
field `K`, the fixed subalgebra `B^G` is étale over `K`.

Compared with the package field `fixed_etale`, the base is a field, and in exchange the
module-finiteness hypothesis and the tameness hypothesis `IsUnit (Fintype.card G : A)` are
both dropped.  This is the field-base instance of the invariant-theoretic quotient step of
§7 of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`). -/
theorem etale_fixedPoints_of_etale_over_field
    {K : Type u} {B : Type v} {G : Type w} [Field K] [CommRing B] [Algebra K B]
    [Algebra.Etale K B] [Group G] [Fintype G] (rho : G →* (B ≃ₐ[K] B)) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G K B := SMul.comp.smulCommClass ⇑rho
    Algebra.Etale K (FixedPoints.subalgebra K B G) := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
  letI : SMulCommClass G K B := SMul.comp.smulCommClass ⇑rho
  exact etale_subalgebra_of_etale_over_field (FixedPoints.subalgebra K B G)

end Verified
end VasiuICM
