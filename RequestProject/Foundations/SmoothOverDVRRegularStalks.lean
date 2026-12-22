import RequestProject.Foundations.SmoothGenericFibreRegular
import RequestProject.Foundations.LocalizationQuotientAtPrime
import RequestProject.External.FLT.SmoothRegular.FlatLocalAscent

/-!
# Smooth over a discrete valuation ring ⇒ regular local rings

`CURRENT_FRONTIER.md` (revision 5.25) records, as the single remaining hypothesis
of Va3 6.2.3's field `N` for the smooth test class
(`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`),
the implication

> smooth over a discrete valuation ring ⇒ regular local rings,

noting that it "needs regularity of smooth algebras over a regular base".  This
file proves that implication **at the level of rings**, modulo the one input that
pinned Mathlib does not provide, namely regularity of the stalks of a smooth
algebra over a *field* (`SmoothFieldFiberRegularStalksInput`, the closure ported
in `RequestProject/External/FLT/SmoothRegular/`).

The argument is the classical two-case one, for `O` the arithmetic base of
[Va3, 3.2.3] with uniformizer `ϖ`, `A` a smooth `O`-algebra and `p` a prime of
`A`:

* if `ϖ ∉ p` then `A_p` is a localization of the smooth `Frac O`-algebra
  `A[1/ϖ]` —
  `VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_notMem`;
* if `ϖ ∈ p` then `A_p` is flat and local over the regular local ring `O` with
  special fibre the local ring of the smooth residue-field algebra `A ⧸ m_O A`,
  so regularity ascends by the flat local ascent
  `RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient`.

## Contents (no `sorry`, no new axioms)

* `VasiuICM.Foundations.smooth_specialFibre` — the special fibre `A ⧸ m_O A` is
  smooth over the residue field of `O`.
* `VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_mem` —
  the special-fibre case.
* `VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_dvr` —
  both cases together: every local ring of a smooth algebra over a discrete
  valuation ring is regular.
* `VasiuICM.Foundations.isRegularRing_of_smooth_dvr` — the global form.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

universe u

open IsLocalRing TensorProduct

namespace VasiuICM.Foundations

/-- **The fibre of a smooth algebra is smooth over the corresponding quotient of
the base**: for an ideal `I` of `O` and a smooth `O`-algebra `A`, the quotient
`A ⧸ IA` is a smooth `O ⧸ I`-algebra.  This is base change of smoothness along
`O → O ⧸ I`, transported along the identification `A ⧸ IA ≃ (O ⧸ I) ⊗_O A`.

Applied to the maximal ideal of the arithmetic base `O` of [Va3, 3.2.3], it says
that the special fibre of a smooth `O`-scheme is smooth over the residue
field. -/
theorem smooth_specialFibre (O A : Type u) [CommRing O] [CommRing A]
    [Algebra O A] [Algebra.Smooth O A] (I : Ideal O) :
    Algebra.Smooth (O ⧸ I) (A ⧸ I.map (algebraMap O A)) := by
  haveI : Algebra.Smooth (O ⧸ I) ((O ⧸ I) ⊗[O] A) := Algebra.Smooth.baseChange O A (O ⧸ I)
  refine Algebra.Smooth.of_equiv (A := (O ⧸ I) ⊗[O] A)
    (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm O (O ⧸ I) A).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm.toRingEquiv) ?_)
  intro x
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, smul_tmul',
    Algebra.TensorProduct.comm_tmul]
  rw [smul_eq_mul, mul_one, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul]
  rfl

/-- **The special-fibre case of "smooth over a discrete valuation ring ⇒ regular
local rings"**: if `A` is smooth over the discrete valuation ring `O` and the
prime `p` of `A` contains the extension of the maximal ideal of `O`, then `A_p`
is a regular local ring.

`A_p` is noetherian, flat and local over the regular local ring `O`, and its
fibre `A_p ⧸ m_O A_p` is the local ring of the smooth residue-field algebra
`A ⧸ m_O A` at the image of `p` (`VasiuICM.Foundations.quotientAtPrimeEquiv`),
hence regular by the smooth-over-a-field input; the flat local ascent then gives
regularity of `A_p`. -/
theorem isRegularLocalRing_localization_atPrime_of_smooth_mem
    (hinput : SmoothFieldFiberRegularStalksInput.{u})
    (O A : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    (p : Ideal A) [hp : p.IsPrime] (hpm : (maximalIdeal O).map (algebraMap O A) ≤ p) :
    _root_.IsRegularLocalRing (Localization.AtPrime p) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  haveI : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  haveI : Module.Flat O (Localization.AtPrime p) := Module.Flat.trans O A (Localization.AtPrime p)
  haveI : IsLocalHom (algebraMap O (Localization.AtPrime p)) := by
    constructor
    intro a ha
    by_contra hna
    have hmem : a ∈ maximalIdeal O := hna
    have h1 : algebraMap O (Localization.AtPrime p) a ∈
        maximalIdeal (Localization.AtPrime p) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal,
        IsScalarTower.algebraMap_apply O A (Localization.AtPrime p)]
      exact Ideal.mem_map_of_mem _ (hpm (Ideal.mem_map_of_mem _ hmem))
    exact (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ha)
  haveI hqp : (p.map (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O A)))).IsPrime :=
    isPrime_map_quotientMk _ p hpm
  letI : Algebra (O ⧸ maximalIdeal O) (A ⧸ (maximalIdeal O).map (algebraMap O A)) :=
    Ideal.Quotient.algebraQuotientMapQuotient
  haveI hsm : Algebra.Smooth (O ⧸ maximalIdeal O)
      (A ⧸ (maximalIdeal O).map (algebraMap O A)) := smooth_specialFibre O A (maximalIdeal O)
  haveI : _root_.IsRegularLocalRing (Localization.AtPrime
      (p.map (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O A))))) :=
    @hinput (O ⧸ maximalIdeal O) (A ⧸ (maximalIdeal O).map (algebraMap O A))
      (Ideal.Quotient.field _) _ _ hsm _ hqp
  obtain ⟨e⟩ := quotientAtPrimeEquiv ((maximalIdeal O).map (algebraMap O A)) p hpm _ rfl
  haveI : _root_.IsRegularLocalRing (Localization.AtPrime p ⧸
      ((maximalIdeal O).map (algebraMap O A)).map (algebraMap A (Localization.AtPrime p))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hmapeq : (maximalIdeal O).map (algebraMap O (Localization.AtPrime p))
      = ((maximalIdeal O).map (algebraMap O A)).map (algebraMap A (Localization.AtPrime p)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient O
    (Localization.AtPrime p) (by rw [hmapeq]; infer_instance)

/-- **Smooth over a discrete valuation ring ⇒ regular local rings** (the ring-level
form of the remaining hypothesis of Va3 6.2.3's field `N`): every localization at
a prime of a smooth algebra over a discrete valuation ring is a regular local
ring, given the regularity of the stalks of smooth algebras over fields. -/
theorem isRegularLocalRing_localization_atPrime_of_smooth_dvr
    (hinput : SmoothFieldFiberRegularStalksInput.{u})
    (O A : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    (p : Ideal A) [hp : p.IsPrime] :
    _root_.IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases hmem : algebraMap O A ϖ ∈ p
  · refine isRegularLocalRing_localization_atPrime_of_smooth_mem hinput O A p ?_
    have hspan : maximalIdeal O = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
    rw [hspan, Ideal.map_span]
    simpa using! Ideal.span_le.2 (by simpa using! hmem)
  · exact isRegularLocalRing_localization_atPrime_of_smooth_notMem hinput O A hϖ p hmem

/-- **A smooth algebra over a discrete valuation ring is a regular ring**: the
global form of `isRegularLocalRing_localization_atPrime_of_smooth_dvr`, i.e. all
its local rings are regular. -/
theorem isRegularRing_of_smooth_dvr
    (hinput : SmoothFieldFiberRegularStalksInput.{u})
    (O A : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A] :
    IsRegularRing A := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  refine isRegularRing_iff.mpr ?_
  intro p hp
  exact isRegularLocalRing_localization_atPrime_of_smooth_dvr hinput O A p

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.smooth_specialFibre
#print axioms VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_mem
#print axioms VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_dvr
#print axioms VasiuICM.Foundations.isRegularRing_of_smooth_dvr
