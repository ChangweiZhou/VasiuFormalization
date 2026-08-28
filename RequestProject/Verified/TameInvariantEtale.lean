import RequestProject.Verified.TameInvariantFieldFibre
import RequestProject.Verified.TameInvariantRetract

/-!
# Invariants of a tame finite group action on an étale algebra are étale

This module completes, unconditionally and over an *arbitrary* commutative base ring, the
"standard invariant theory" input of §7 of `Vasiu_integral_models_streamlined.tex`
(Lemma `lem:free-quotient`, Proposition `prop:downward-descent`), which the project had
isolated as the unproved hypothesis
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`.

The argument assembles the three previously verified halves:

* `VasiuICM.Verified.finite_fixedPoints_of_isUnit_card` and
  `VasiuICM.Verified.flat_fixedPoints_of_isUnit_card` — the Reynolds retraction makes `B^G`
  a module direct summand of `B`, hence module-finite and flat over the base;
* `VasiuICM.Verified.etale_baseChange_fixedPoints_over_field` — every field fibre of `B^G`
  is étale;

together with a fibrewise criterion for formal unramifiedness proved here
(`VasiuICM.Verified.formallyUnramified_of_residueField_fibres`) and Mathlib's
`Algebra.Etale.of_formallyUnramified_of_flat`.

Main results:

* `VasiuICM.Verified.finitePresentation_fixedPoints_of_isUnit_card` — `B^G` is a finitely
  presented `A`-algebra;
* `VasiuICM.Verified.formallyUnramified_of_residueField_fibres` — a module-finite algebra
  of finite type all of whose residue-field fibres are formally unramified is formally
  unramified;
* `VasiuICM.Verified.etale_fixedPoints_of_tame` — **the invariants of a tame finite group
  action on an étale algebra form an étale algebra**.
-/

universe u v w t

namespace VasiuICM
namespace Verified

open Algebra
open scoped TensorProduct

section FibrewiseUnramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **A fibrewise criterion for formal unramifiedness.**

If `S` is a module-finite `R`-algebra of finite type and, for every prime `p` of `R`, the
fibre `κ(p) ⊗[R] S` has vanishing module of Kähler differentials over `κ(p)`, then `S` is
formally unramified over `R`.

The module `Ω[S⁄R]` is a finite `R`-module, so it vanishes as soon as its support is empty,
and its support is detected by the residue-field fibres; base change of Kähler differentials
identifies `κ(p) ⊗[R] Ω[S⁄R]` with `Ω[(κ(p) ⊗[R] S)⁄κ(p)]`.

This is the fibrewise step needed to upgrade the fibrewise étaleness of
`VasiuICM.Verified.etale_baseChange_fixedPoints_over_field` to the integral statement used
in §7 of `Vasiu_integral_models_streamlined.tex`. -/
theorem formallyUnramified_of_residueField_fibres
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [Module.Finite R S]
    (h : ∀ p : PrimeSpectrum R,
      Subsingleton (Ω[(p.asIdeal.ResidueField ⊗[R] S)⁄p.asIdeal.ResidueField])) :
    Algebra.FormallyUnramified R S := by
  rw [Algebra.formallyUnramified_iff]
  haveI : Module.Finite R (Ω[S⁄R]) := Module.Finite.trans S _
  rw [← Module.support_eq_empty_iff (R := R)]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  intro hnt
  have e := KaehlerDifferential.tensorKaehlerEquivBase R p.asIdeal.ResidueField S
      (p.asIdeal.ResidueField ⊗[R] S)
  haveI := h p
  exact absurd e.toEquiv.subsingleton (not_subsingleton _)

end FibrewiseUnramified

section Main

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
variable [MulSemiringAction G B] [SMulCommClass G A B]
variable (A B G)

/-- **The invariants of a tame finite group action are a finitely presented algebra.**

If `B` is a finitely presented, module-finite `A`-algebra, a finite group `G` acts on `B`
by `A`-algebra automorphisms and `|G|` is invertible in `A`, then `B^G` is a finitely
presented `A`-algebra.

The Reynolds retraction of `RequestProject/Verified/TameInvariantRetract.lean` exhibits
`B^G` as a quotient of `B` with finitely generated kernel, whence finite presentation as a
module and therefore, being module-finite, as an algebra.  This supplies the finiteness
hypothesis of `Algebra.Etale.of_formallyUnramified_of_flat` in the invariant-theoretic
step of §7 of `Vasiu_integral_models_streamlined.tex`. -/
theorem finitePresentation_fixedPoints_of_isUnit_card
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    (hcard : IsUnit (Fintype.card G : A)) :
    Algebra.FinitePresentation A (FixedPoints.subalgebra A B G) := by
  obtain ⟨u, hu⟩ := hcard
  have hu' : ((u⁻¹ : Aˣ) : A) * (Fintype.card G : A) = 1 := by rw [← hu]; simp
  set r := reynolds A B G ((u⁻¹ : Aˣ) : A) with hr
  have hsurj : Function.Surjective r := reynolds_surjective A B G _ hu'
  haveI : Module.Finite A (FixedPoints.subalgebra A B G) :=
    finite_fixedPoints_of_isUnit_card A B G ⟨u, hu⟩
  haveI : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  have hker : (LinearMap.ker r).FG := by
    have hval : r ∘ₗ (FixedPoints.subalgebra A B G).val.toLinearMap = LinearMap.id :=
      reynolds_comp_val A B G _ hu'
    have : LinearMap.ker r
        = LinearMap.range (LinearMap.id - (FixedPoints.subalgebra A B G).val.toLinearMap ∘ₗ r) := by
      ext x
      constructor
      · intro hx
        refine ⟨x, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp,
          Function.comp_apply]
        rw [LinearMap.mem_ker] at hx
        rw [hx]
        simp
      · rintro ⟨y, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.coe_comp, Function.comp_apply, map_sub]
        have := LinearMap.congr_fun hval (r y)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
        rw [this, sub_self]
    rw [this]
    exact Submodule.fg_range _
  haveI : Module.FinitePresentation A (FixedPoints.subalgebra A B G) :=
    Module.finitePresentation_of_surjective r hsurj hker
  exact (Module.FinitePresentation.iff_finitePresentation_of_finite A
    (FixedPoints.subalgebra A B G)).mp inferInstance

/-- **Invariants of a tame finite group action on an étale algebra are étale.**

Let `A` be a commutative ring, `B` a module-finite étale `A`-algebra, and `G` a finite
group acting on `B` by `A`-algebra automorphisms with `|G|` invertible in `A`.  Then the
invariant subalgebra `B^G` is étale over `A`.

This is exactly the "standard invariant theory" input used in §7 of
`Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`), previously isolated in the project as the unproved hypothesis
`VasiuICM.Conditional.TameFiniteEtaleInvariantPackage.fixed_etale`; it is now a theorem.

Proof: `B^G` is flat and module-finite over `A` by the Reynolds retraction, finitely
presented as an `A`-algebra, and formally unramified because all of its residue-field
fibres `κ(p) ⊗[A] B^G` are étale over `κ(p)`; conclude with
`Algebra.Etale.of_formallyUnramified_of_flat`. -/
theorem etale_fixedPoints_of_tame
    [Module.Finite A B] [Algebra.Etale A B] (hcard : IsUnit (Fintype.card G : A)) :
    Algebra.Etale A (FixedPoints.subalgebra A B G) := by
  haveI : Module.Finite A (FixedPoints.subalgebra A B G) :=
    finite_fixedPoints_of_isUnit_card A B G hcard
  haveI : Module.Flat A (FixedPoints.subalgebra A B G) :=
    flat_fixedPoints_of_isUnit_card A B G hcard
  haveI : Algebra.FinitePresentation A (FixedPoints.subalgebra A B G) :=
    finitePresentation_fixedPoints_of_isUnit_card A B G hcard
  haveI : Algebra.FormallyUnramified A (FixedPoints.subalgebra A B G) := by
    refine formallyUnramified_of_residueField_fibres A _ fun p => ?_
    haveI : Algebra.Etale p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[A] (FixedPoints.subalgebra A B G)) :=
      etale_baseChange_fixedPoints_over_field A B G p.asIdeal.ResidueField hcard
    exact (Algebra.formallyUnramified_iff _ _).mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Main

section PackageForm

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]

/-- **Étaleness of the invariants, in the action form used by the project's package.**

The hypothesis shape matches `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`: the
action is given by a group homomorphism `rho : G →* (B ≃ₐ[A] B)` and tameness by
`IsUnit (Fintype.card G : A)`.  The conclusion is exactly the package's `fixed_etale`. -/
theorem etale_fixedPoints_of_hom (rho : G →* (B ≃ₐ[A] B))
    (hfinite : Module.Finite A B) (hetale : Algebra.Etale A B)
    (hcard : IsUnit (Fintype.card G : A)) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
    Algebra.Etale A (FixedPoints.subalgebra A B G) := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ rho
  letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑rho
  haveI := hfinite
  haveI := hetale
  exact etale_fixedPoints_of_tame A B G hcard

end PackageForm

end Verified
end VasiuICM
