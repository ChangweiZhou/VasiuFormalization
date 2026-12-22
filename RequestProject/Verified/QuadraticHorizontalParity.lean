import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Unramified.Field
import RequestProject.Conditional.CompletedFirstBadStage
import RequestProject.Conditional.StandardHenselianLocalAlgebra

/-!
# Horizontal parity from the reduced special fibre

This file develops the horizontal step in the completed local argument directly
from reduction modulo a horizontal prime.  It deliberately avoids identifying
the normal algebra with an explicit quadratic polynomial quotient.
-/

namespace VasiuICM.Verified

/-- **Étale base change to a quotient.**

For an étale algebra `A → B`, quotienting by an ideal of the base gives an
étale algebra `A/I → B/IB`.  This is the standard tensor-product base-change
identification. -/
theorem etale_quotient_map
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hEtale : Algebra.Etale A B) (I : Ideal A) :
    Algebra.Etale (A ⧸ I) (B ⧸ Ideal.map (algebraMap A B) I) := by
  letI : Algebra.Etale A B := hEtale
  haveI ht : Algebra.Etale (A ⧸ I) (TensorProduct A (A ⧸ I) B) :=
    Algebra.Etale.baseChange A B (A ⧸ I)
  let er : TensorProduct A (A ⧸ I) B ≃+* (B ⧸ Ideal.map (algebraMap A B) I) :=
    (Algebra.TensorProduct.comm A (A ⧸ I) B).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toRingEquiv
  let e : TensorProduct A (A ⧸ I) B ≃ₐ[A ⧸ I]
      (B ⧸ Ideal.map (algebraMap A B) I) :=
    AlgEquiv.ofRingEquiv (f := er) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm
        (1 ⊗ₜ[A] Ideal.Quotient.mk I a) = _
      rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul]
      simp [Algebra.smul_def])
  exact Algebra.Etale.of_equiv e

/-- **An étale algebra over a field is reduced.** -/
theorem isReduced_of_etale_field
    {K C : Type*} [CommRing K] [CommRing C] [Algebra K C]
    (hK : IsField K) (h : Algebra.Etale K C) : IsReduced C := by
  letI : Field K := hK.toField
  letI : Algebra.Etale K C := h
  haveI : Algebra.FormallyUnramified K C :=
    Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp
      (Algebra.Etale.formallyEtale (R := K) (A := C)) |>.1
  haveI : Algebra.EssFiniteType K C := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K C

/-- **Reduced special fibre from formal unramifiedness alone.**

If `A → B` is formally unramified and essentially of finite type, and `A/I` is a
field, then the special fibre `B/IB ≅ (A/I) ⊗_A B` is reduced.  This is the exact
content the square obstruction below needs, and — unlike full étaleness
(`Algebra.Etale`, which bundles finite *presentation*) — it survives localization
at a prime, where the finite-presentation component genuinely fails.  See
`no_square_eq_prime_mul_unit_of_etale_localization` and the horizontal
localization module for why the weaker hypothesis is the correct one. -/
theorem isReduced_specialFibre_of_formallyUnramified_essFiniteType
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
    {I : Ideal A} (hI : IsField (A ⧸ I)) :
    IsReduced (B ⧸ Ideal.map (algebraMap A B) I) := by
  letI : Field (A ⧸ I) := hI.toField
  -- Base change of a formally unramified, essentially-finite-type map along the
  -- quotient `A → A/I`; the special fibre is `(A/I) ⊗_A B`.
  haveI : Algebra.FormallyUnramified (A ⧸ I) (TensorProduct A (A ⧸ I) B) := inferInstance
  haveI : Algebra.EssFiniteType (A ⧸ I) (TensorProduct A (A ⧸ I) B) := inferInstance
  -- A formally unramified, essentially-finite-type algebra over a field is reduced.
  haveI : IsReduced (TensorProduct A (A ⧸ I) B) :=
    Algebra.FormallyUnramified.isReduced_of_field (A ⧸ I) _
  -- Transport reducedness across `(A/I) ⊗_A B ≃+* B/IB`.
  let er : TensorProduct A (A ⧸ I) B ≃+*
      (B ⧸ Ideal.map (algebraMap A B) I) :=
    (Algebra.TensorProduct.comm A (A ⧸ I) B).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toRingEquiv
  exact isReduced_of_injective er.symm er.symm.injective

/-- **Reduced-special-fibre square obstruction.**

Let `A → B` be a formally unramified, essentially-finite-type map of local
domains and let `q` be a prime element of `A`.  A square in `B` cannot equal `q`
times a unit.  Indeed, formal unramifiedness after base change modulo `q` makes
`B/qB` reduced.  Thus `y² ∈ qB` implies `y ∈ qB`; cancellation then says a
multiple of `q` is a unit, contradicting locality.  This is the
radical-special-fibre argument used in the source's horizontal quadratic step.

The hypotheses are deliberately `FormallyUnramified` + `EssFiniteType` rather than
`Algebra.Etale`: the argument only uses reducedness of the special fibre, and the
weaker pair is exactly what is available after localizing an étale map at a prime
(where the finite-presentation half of `Algebra.Etale` fails). -/
theorem no_square_eq_prime_mul_unit_of_unramified_localization
    {A B : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra A B] [FaithfulSMul A B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
    {q u : A} (hq : Prime q)
    (hfield : IsField (A ⧸ Ideal.span {q}))
    (hqB : algebraMap A B q ∈ IsLocalRing.maximalIdeal B)
    (hu : IsUnit u) (y : B)
    (hy : y ^ 2 = algebraMap A B q * algebraMap A B u) : False := by
  let J := Ideal.map (algebraMap A B) (Ideal.span {q})
  haveI hred : IsReduced (B ⧸ Ideal.map (algebraMap A B) (Ideal.span {q})) :=
    isReduced_specialFibre_of_formallyUnramified_essFiniteType (I := Ideal.span {q}) hfield
  have hrad : J.IsRadical := by
    exact (Ideal.isRadical_iff_quotient_reduced J).2 inferInstance
  have hy2J : y ^ 2 ∈ J := by
    rw [hy]
    exact J.mul_mem_right _
      (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self q))
  have hyJ : y ∈ J :=
    (Ideal.isRadical_iff_pow_one_lt 2 (by omega)).1 hrad y hy2J
  have hyJ' : y ∈ Ideal.span {algebraMap A B q} := by
    simpa [J, Ideal.map_span, Set.image_singleton] using! hyJ
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hyJ'
  have hq0 : algebraMap A B q ≠ 0 := by
    simpa using! (FaithfulSMul.algebraMap_injective A B).ne hq.ne_zero
  have hc : algebraMap A B q * b ^ 2 = algebraMap A B u := by
    apply mul_left_cancel₀ hq0
    calc
      algebraMap A B q * (algebraMap A B q * b ^ 2) =
          (algebraMap A B q * b) ^ 2 := by ring
      _ = y ^ 2 := by rw [hb]
      _ = algebraMap A B q * algebraMap A B u := hy
  have hunitq : IsUnit (algebraMap A B q) :=
    isUnit_of_dvd_unit ⟨b ^ 2, hc.symm⟩ (hu.map (algebraMap A B))
  rw [IsLocalRing.mem_maximalIdeal] at hqB
  exact hqB hunitq

/-- **Historical étale wrapper for the reduced-special-fibre square obstruction.**
An étale local map is formally unramified and essentially of finite type, so the
preferred weaker obstruction applies. -/
theorem no_square_eq_prime_mul_unit_of_etale_localization
    {A B : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra A B] [FaithfulSMul A B]
    (hEtale : Algebra.Etale A B) {q u : A} (hq : Prime q)
    (hfield : IsField (A ⧸ Ideal.span {q}))
    (hqB : algebraMap A B q ∈ IsLocalRing.maximalIdeal B)
    (hu : IsUnit u) (y : B)
    (hy : y ^ 2 = algebraMap A B q * algebraMap A B u) : False := by
  letI : Algebra.Etale A B := hEtale
  exact no_square_eq_prime_mul_unit_of_unramified_localization hq hfield hqB hu y hy

end VasiuICM.Verified
