import RequestProject.Foundations.StandardSmoothRegular
import RequestProject.Foundations.SmoothOverDVRRegularStalks

/-!
# Smooth over a regular base ring ⇒ regular

The previous rounds proved "smooth over a discrete valuation ring ⇒ regular local rings", the
form Va3 6.2.3's field `N` consumes over the arithmetic base `O` of [Va3, 3.2.3].  Now that the
field case is a theorem (`smoothFieldFiberRegularStalksInput`), the same argument works over an
arbitrary regular base ring, with the one-dimensional case-split replaced by localization of the
base at the contracted prime.  This file records that general form, which pinned Mathlib does not
contain.

## Contents (no `sorry`, no new axioms)

* `VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot` — the
  *generic-fibre* case: over a domain, a prime of a smooth algebra contracting to `⊥` has a
  regular local ring.
* `VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_regular` — **smooth over a
  regular ring ⇒ regular local rings**.
* `VasiuICM.Foundations.isRegularRing_of_smooth_over_regular` — the global form.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

universe u

open IsLocalRing TensorProduct

namespace VasiuICM.Foundations

/-- **The generic-fibre case over a domain**: if `A` is a smooth algebra over a domain `O` and
the prime `q` of `A` contracts to the zero ideal of `O`, then `A_q` is a regular local ring.

`A ⊗_O Frac O` is smooth over the field `Frac O` (base change), it is the localization of `A` at
the image of the nonzero elements of `O`, and `A_q` is one of its localizations because `q` meets
that image only in `0`.  So this is `smoothFieldFiberRegularStalksInput` transported along that
identification. -/
theorem isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot
    (O A : Type u) [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    (q : Ideal A) [hq : q.IsPrime] (hcomap : q.comap (algebraMap O A) = ⊥) :
    _root_.IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  letI : Algebra (FractionRing O) (FractionRing O ⊗[O] A) := Algebra.TensorProduct.leftAlgebra
  letI : Algebra A (FractionRing O ⊗[O] A) := Algebra.TensorProduct.rightAlgebra
  set A' := FractionRing O ⊗[O] A with hA'
  haveI hsm : Algebra.Smooth (FractionRing O) A' := Algebra.Smooth.baseChange O A (FractionRing O)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors O)) A' :=
    IsLocalization.tensorRight (R := O) (S := A) (A := FractionRing O) (nonZeroDivisors O)
  set M : Submonoid A := Algebra.algebraMapSubmonoid A (nonZeroDivisors O) with hM
  -- `A_q` is a localization of `A'`
  have hdisj : Disjoint (M : Set A) (q : Set A) := by
    rw [Set.disjoint_left]
    rintro x ⟨y, hy, rfl⟩ hxq
    have : y ∈ q.comap (algebraMap O A) := hxq
    rw [hcomap] at this
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hy) this
  haveI hq' : (q.map (algebraMap A A')).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M A' q hq hdisj
  have hcm : (q.map (algebraMap A A')).comap (algebraMap A A') = q :=
    IsLocalization.under_map_of_isPrime_disjoint M A' hq hdisj
  haveI hregq' : _root_.IsRegularLocalRing (Localization.AtPrime (q.map (algebraMap A A'))) :=
    smoothFieldFiberRegularStalksInput (FractionRing O) A' hsm (q.map (algebraMap A A'))
  have htrans : IsLocalization.AtPrime
      (Localization.AtPrime (q.map (algebraMap A A')))
      ((q.map (algebraMap A A')).comap (algebraMap A A')) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
      (Localization.AtPrime (q.map (algebraMap A A'))) (q.map (algebraMap A A'))
  haveI : IsLocalization q.primeCompl (Localization.AtPrime (q.map (algebraMap A A'))) :=
    kmf2_polyasc_isLocalization_primeCompl_congr hcm _ htrans
  exact kmf2_polyasc_isRegularLocalRing_atPrime_of_isLocalization_primeCompl q
    (Localization.AtPrime (q.map (algebraMap A A'))) inferInstance hregq'

/-- **Smooth over a regular ring ⇒ regular local rings.**  Every localization at a prime of a
smooth algebra over a regular ring is a regular local ring.  This is the general form of the
previous round's "smooth over a discrete valuation ring ⇒ regular local rings" (the hypothesis
of Va3 6.2.3's field `N` for the smooth test class): localizing the base at the contracted prime
`p` replaces the one-dimensional case split, the fibre is the local ring of the smooth
`O ⧸ p`-algebra `A ⧸ pA` at a prime contracting to `⊥`, and the flat local ascent concludes. -/
theorem isRegularLocalRing_atPrime_of_smooth_over_regular
    (O A : Type u) [CommRing O] [IsRegularRing O] [CommRing A] [Algebra O A]
    [Algebra.Smooth O A] (q : Ideal A) [hq : q.IsPrime] :
    _root_.IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  set p : Ideal O := q.comap (algebraMap O A) with hp
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  haveI hOreg : _root_.IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_localization p
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
  -- the localized base acts on `A_q`
  have hunits : ∀ y : p.primeCompl,
      IsUnit (algebraMap O (Localization.AtPrime q) (y : O)) := by
    rintro ⟨y, hy⟩
    have hyq : algebraMap O A y ∈ q.primeCompl := by
      intro hmem
      exact hy hmem
    have he : algebraMap O (Localization.AtPrime q) y
        = algebraMap A (Localization.AtPrime q) (algebraMap O A y) :=
      IsScalarTower.algebraMap_apply O A (Localization.AtPrime q) y
    rw [he]
    exact IsLocalization.map_units (Localization.AtPrime q) ⟨algebraMap O A y, hyq⟩
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p) hunits).toAlgebra
  haveI : IsScalarTower O (Localization.AtPrime p) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunits x).symm)
  -- flatness over the localized base
  haveI : Module.Flat O (Localization.AtPrime q) :=
    Module.Flat.trans O A (Localization.AtPrime q)
  haveI : IsLocalizedModule p.primeCompl
      (LinearMap.id : Localization.AtPrime q →ₗ[O] Localization.AtPrime q) :=
    isLocalizedModule_id (S := p.primeCompl) (M := Localization.AtPrime q)
      (Localization.AtPrime p)
  haveI : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.Flat.of_isLocalizedModule (Rp := Localization.AtPrime p) (S := p.primeCompl)
      (LinearMap.id : Localization.AtPrime q →ₗ[O] Localization.AtPrime q)
  have hIq : p.map (algebraMap O A) ≤ q := by
    rw [Ideal.map_le_iff_le_comap]
  -- the extension of the maximal ideal of the base
  have hmaxmap : (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
      = (p.map (algebraMap O A)).map (algebraMap A (Localization.AtPrime q)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
      Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hle : (p.map (algebraMap O A)).map (algebraMap A (Localization.AtPrime q))
      ≤ maximalIdeal (Localization.AtPrime q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
    exact Ideal.mem_map_of_mem _ (hIq hx)
  -- the structure map of the localized base is local
  haveI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    constructor
    intro x hx
    by_contra hxu
    have hxm : x ∈ maximalIdeal (Localization.AtPrime p) := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hmem : algebraMap (Localization.AtPrime p) (Localization.AtPrime q) x
        ∈ maximalIdeal (Localization.AtPrime q) := by
      refine hle ?_
      rw [← hmaxmap]
      exact Ideal.mem_map_of_mem _ hxm
    exact (maximalIdeal.isMaximal (Localization.AtPrime q)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem hx)
  -- the fibre is the local ring of the smooth `O ⧸ p`-algebra `A ⧸ pA`
  haveI hqbar : (q.map (Ideal.Quotient.mk (p.map (algebraMap O A)))).IsPrime :=
    isPrime_map_quotientMk (p.map (algebraMap O A)) q hIq
  haveI hsmoothFibre : Algebra.Smooth (O ⧸ p) (A ⧸ p.map (algebraMap O A)) :=
    smooth_specialFibre O A p
  have hcomapbot : (q.map (Ideal.Quotient.mk (p.map (algebraMap O A)))).comap
      (algebraMap (O ⧸ p) (A ⧸ p.map (algebraMap O A))) = ⊥ := by
    ext o
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective o
    simp only [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hmem
      have halg : algebraMap (O ⧸ p) (A ⧸ p.map (algebraMap O A)) (Ideal.Quotient.mk p o)
          = Ideal.Quotient.mk (p.map (algebraMap O A)) (algebraMap O A o) := rfl
      rw [halg] at hmem
      have hmem' : algebraMap O A o ∈ q := by
        have := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmem
        obtain ⟨y, hy, hyeq⟩ := this
        have : algebraMap O A o - y ∈ p.map (algebraMap O A) :=
          Ideal.Quotient.eq.1 hyeq.symm
        have h2 : algebraMap O A o - y ∈ q := hIq this
        simpa using! q.add_mem h2 hy
      exact hmem'
    · intro hmem
      have halg : algebraMap (O ⧸ p) (A ⧸ p.map (algebraMap O A)) (Ideal.Quotient.mk p o)
          = Ideal.Quotient.mk (p.map (algebraMap O A)) (algebraMap O A o) := rfl
      rw [halg]
      exact Ideal.mem_map_of_mem _ (hIq (Ideal.mem_map_of_mem _ hmem))
  haveI hfibrereg : _root_.IsRegularLocalRing
      (Localization.AtPrime (q.map (Ideal.Quotient.mk (p.map (algebraMap O A))))) :=
    isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot (O ⧸ p)
      (A ⧸ p.map (algebraMap O A)) _ hcomapbot
  obtain ⟨efib⟩ := quotientAtPrimeEquiv (p.map (algebraMap O A)) q hIq
    (q.map (Ideal.Quotient.mk (p.map (algebraMap O A)))) rfl
  haveI : _root_.IsRegularLocalRing (Localization.AtPrime q ⧸
      (p.map (algebraMap O A)).map (algebraMap A (Localization.AtPrime q))) :=
    _root_.IsRegularLocalRing.of_ringEquiv efib.symm
  refine RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient
    (Localization.AtPrime p) (Localization.AtPrime q) ?_
  rw [hmaxmap]
  infer_instance

/-- **A smooth algebra over a regular ring is a regular ring**: the global form of
`isRegularLocalRing_atPrime_of_smooth_over_regular`. -/
theorem isRegularRing_of_smooth_over_regular
    (O A : Type u) [CommRing O] [IsRegularRing O] [CommRing A] [Algebra O A]
    [Algebra.Smooth O A] : IsRegularRing A := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  refine isRegularRing_iff.mpr ?_
  intro q hq
  exact isRegularLocalRing_atPrime_of_smooth_over_regular O A q

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_domain_of_comap_eq_bot
#print axioms VasiuICM.Foundations.isRegularLocalRing_atPrime_of_smooth_over_regular
#print axioms VasiuICM.Foundations.isRegularRing_of_smooth_over_regular
