/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_NeronModelInfra_exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob fd90f3f09de1fabc2eb08fe31dcaaf103a3a514c.
Modified 2026-10-09: split the genuine ring, geometric support and gluing producers;
use narrow imports and ordinary namespaces. Mathematical hypotheses are retained.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,NOS_CLOSED_DILATATION_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicAffineDilatation
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.DiscreteValuationRing.Basic

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
namespace NeronClosedDilatation
section Dictionary

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

noncomputable def secTop (π : R) : Γ(X, ⊤) :=
  f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)

noncomputable def sec (π : R) (U : X.Opens) : Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom (secTop f π)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem sec_def (π : R) (U : X.Opens) : sec f π U =
    (X.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)) :=
  rfl

noncomputable def toSec (U : X.Opens) : R →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem toSec_apply (π : R) (U : X.Opens) : toSec f U π = sec f π U := rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem map_sec (π : R) {U V : X.Opens} (i : op U ⟶ op V) :
    (X.presheaf.map i).hom (sec f π U) = sec f π V := by
  simp only [sec, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_basicOpen_secTop_iff (π : R) (x : X) :
    x ∈ X.basicOpen (secTop f π) ↔ π ∉ (f x).asIdeal := by
  have h : f ⁻¹ᵁ (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π) =
      X.basicOpen (secTop f π) := Scheme.preimage_basicOpen f _
  rw [← h, basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen π (f x)

theorem eq_closedPoint_iff {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (q : PrimeSpectrum R) : q = IsLocalRing.closedPoint R ↔ π ∈ q.asIdeal := by
  constructor
  · rintro rfl
    change π ∈ IsLocalRing.maximalIdeal R
    rw [hπ]; exact Ideal.mem_span_singleton_self π
  · intro h
    apply PrimeSpectrum.ext
    change q.asIdeal = IsLocalRing.maximalIdeal R
    have hle : IsLocalRing.maximalIdeal R ≤ q.asIdeal := by
      rw [hπ, Ideal.span_singleton_le_iff_mem]; exact h
    exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le q.isPrime.ne_top hle).symm

theorem mem_basicOpen_secTop_iff' {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (x : X) :
    x ∈ X.basicOpen (secTop f π) ↔ f x ≠ IsLocalRing.closedPoint R :=
  (mem_basicOpen_secTop_iff f π x).trans (eq_closedPoint_iff hπ (f x)).symm.not

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem basicOpen_sec (π : R) (U : X.Opens) :
    X.basicOpen (sec f π U) = U ⊓ X.basicOpen (secTop f π) :=
  Scheme.basicOpen_res X _ _

variable {U : X.Opens} (hU : IsAffineOpen U)

theorem primeIdealOf_fromSpec (q : PrimeSpectrum Γ(X, U))
    (hq : hU.fromSpec q ∈ U) : hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem fromSpec_mem (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨q, rfl⟩

theorem mem_basicOpen_iff_notMem (s : Γ(X, U)) (y : X) (hy : y ∈ U) :
    y ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen s]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen s
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem sec_mem_asIdeal_iff {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (y : X) (hy : y ∈ U) :
    sec f π U ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ↔ f y = IsLocalRing.closedPoint R := by
  have h := mem_basicOpen_iff_notMem hU (sec f π U) y hy
  rw [basicOpen_sec, TopologicalSpace.Opens.mem_inf, mem_basicOpen_secTop_iff' f hπ] at h
  tauto

variable (Y : Set X) (hY : IsClosed Y)

noncomputable def idealY : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨Y, hY⟩

theorem idealY_ideal (V : X.affineOpens) :
    (idealY Y hY).ideal V = PrimeSpectrum.vanishingIdeal (V.2.fromSpec ⁻¹' Y) :=
  Scheme.IdealSheafData.vanishingIdeal_ideal _ _

theorem idealY_ideal' : (idealY Y hY).ideal ⟨U, hU⟩ = PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' Y) :=
  Scheme.IdealSheafData.vanishingIdeal_ideal _ _

theorem mem_iff_ideal_le (y : X) (hy : y ∈ U) :
    y ∈ Y ↔ (idealY Y hY).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [idealY_ideal', ← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hc : IsClosed (hU.fromSpec ⁻¹' Y) := hY.preimage hU.fromSpec.continuous
  erw [hc.closure_eq, Set.mem_preimage]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ Y
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem vanishingIdeal_image_eq :
    PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}) =
      (idealY Y hY).ideal ⟨U, hU⟩ := by
  rw [idealY_ideal']
  congr 1
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    change hU.fromSpec (hU.primeIdealOf y) ∈ Y
    rw [IsAffineOpen.fromSpec_primeIdealOf]; exact hy
  · intro hq
    exact ⟨⟨hU.fromSpec q, fromSpec_mem hU q⟩, hq, primeIdealOf_fromSpec hU q _⟩

variable (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R)
include hYs

theorem sec_mem_ideal {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    sec f π U ∈ (idealY Y hY).ideal ⟨U, hU⟩ := by
  rw [idealY_ideal', PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have := (sec_mem_asIdeal_iff f hU hπ (hU.fromSpec q) (fromSpec_mem hU q)).mpr (hYs _ hq)
  rwa [primeIdealOf_fromSpec] at this

end Dictionary


end NeronClosedDilatation

