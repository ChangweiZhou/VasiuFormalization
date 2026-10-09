/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_NeronModelInfra_exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 93ac2db6a18dde5f7ca0fcc93332d5a0638ca9ce.
Modified 2026-10-09: split geometric support, finite-stratum induction, and the
actual modification theorem; use narrow imports and ordinary namespaces.
Mathematical hypotheses are retained. See Anthropic/{LICENSE,NOTICE}.
-/
import RequestProject.Reuse.AnthropicWeakModelFamily
import RequestProject.Reuse.AnthropicAffineDilatationUniversalProperty
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.DedekindDomain.Basic

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra
universe u
namespace NeronStratumDilatation
section SeparatedCriterion

variable {X₁ X : Scheme.{u}} (v : X₁ ⟶ X) (𝒲 : X₁.OpenCover)

abbrev sqMap (i : 𝒲.I₀) : pullback (𝒲.f i ≫ v) (𝒲.f i ≫ v) ⟶ pullback v v :=
  pullback.map _ _ _ _ (𝒲.f i) (𝒲.f i) (𝟙 X) (Category.comp_id _) (Category.comp_id _)

scoped instance (i : 𝒲.I₀) : IsOpenImmersion (sqMap v 𝒲 i) :=
  MorphismProperty.pullback_map (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl

theorem isSeparated_of_openCover [∀ i, IsSeparated (𝒲.f i ≫ v)]
    (h : ∀ z₁ z₂ : X₁, v z₁ = v z₂ → ∃ i, z₁ ∈ Set.range (𝒲.f i) ∧ z₂ ∈ Set.range (𝒲.f i)) :
    IsSeparated v := by
  have hcov : ⨆ i, (sqMap v 𝒲 i).opensRange = ⊤ := by
    rw [← top_le_iff]
    rintro z -
    obtain ⟨i, h₁, h₂⟩ := h (pullback.fst v v z) (pullback.snd v v z)
      (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition])
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    change z ∈ ((sqMap v 𝒲 i).opensRange : Set _)
    rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map]
    exact ⟨h₁, h₂⟩
  have key : ∀ i, IsClosedImmersion (pullback.diagonal v ∣_ (sqMap v 𝒲 i).opensRange) := by
    intro i
    rw [MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) (morphismRestrictOpensRange _ _)]
    have H := pullback_map_diagonal_isPullback (𝒲.f i) (𝒲.f i) v
    have e : pullback.snd (pullback.diagonal v) (sqMap v 𝒲 i) = H.isoPullback.inv ≫
        pullback.map _ _ _ _ (𝟙 _) (𝟙 _) v (Category.id_comp _).symm (Category.id_comp _).symm := by
      rw [Iso.eq_inv_comp, IsPullback.isoPullback_hom_snd]
    rw [e, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
    haveI : IsIso (pullback.diagonal (𝒲.f i)) := (pullback.isIso_diagonal_iff _).mpr inferInstance
    have e2 : pullback.map _ _ _ _ (𝟙 _) (𝟙 _) v (Category.id_comp (𝒲.f i ≫ v)).symm
        (Category.id_comp (𝒲.f i ≫ v)).symm =
        inv (pullback.diagonal (𝒲.f i)) ≫ pullback.diagonal (𝒲.f i ≫ v) := by
      rw [IsIso.eq_inv_comp]
      ext <;> simp
    rw [e2, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
    exact IsSeparated.isClosedImmersion_diagonal
  exact ⟨IsZariskiLocalAtTarget.of_iSup_eq_top _ hcov key⟩

end SeparatedCriterion

section Restrict

variable {X₁ X : Scheme.{u}} (v : X₁ ⟶ X)

theorem isIso_morphismRestrict_of_le {U W : X.Opens} (hW : IsIso (v ∣_ W)) (h : U ≤ W) : IsIso (v ∣_ U) := by
  have hUeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  have h1 : (MorphismProperty.isomorphisms Scheme.{u}) ((v ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme.{u}) hW _
  rwa [(MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ hUeq)] at h1

theorem isIso_pullback_snd_of_range_subset {T : Scheme.{u}} (k : T ⟶ X) (W : X.Opens) (hW : IsIso (v ∣_ W))
    (hk : ∀ t : T, k t ∈ W) : IsIso (pullback.snd v k) := by
  have hr : Set.range k ⊆ Set.range W.ι := by
    rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι]; exact hk t
  let g := IsOpenImmersion.lift W.ι k hr
  have hg : g ≫ W.ι = k := IsOpenImmersion.lift_fac _ _ _
  haveI : IsIso (pullback.snd v W.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]; infer_instance
  have : ∀ (k' : T ⟶ X), k' = g ≫ W.ι → IsIso (pullback.snd v k') := by
    rintro k' rfl
    have e : pullback.snd v (g ≫ W.ι) =
        (pullbackLeftPullbackSndIso v W.ι g).inv ≫ pullback.snd (pullback.snd v W.ι) g := by
      rw [Iso.eq_inv_comp, pullbackLeftPullbackSndIso_hom_snd]
    rw [e]
    infer_instance
  exact this k hg.symm

theorem isIso_pullback_map {S T : Scheme.{u}} (f : X ⟶ S) (ι : T ⟶ S) (W : X.Opens) (hW : IsIso (v ∣_ W))
    (hι : ∀ t : ↥(pullback f ι), pullback.fst f ι t ∈ W) :
    IsIso (pullback.map (v ≫ f) ι f ι v (𝟙 T) (𝟙 S) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  haveI := isIso_pullback_snd_of_range_subset v (pullback.fst f ι) W hW hι
  have e : pullback.map (v ≫ f) ι f ι v (𝟙 T) (𝟙 S) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) =
      (pullbackRightPullbackFstIso f ι v).inv ≫ pullback.snd v (pullback.fst f ι) := by
    apply pullback.hom_ext
    · simp [pullbackRightPullbackFstIso_inv_snd_fst]
    · simp [pullbackRightPullbackFstIso_inv_snd_snd]
  rw [e]
  infer_instance

theorem isIso_of_isOpenImmersion_of_surjective {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsOpenImmersion g]
    (h : Function.Surjective g) : IsIso g := by
  haveI : Epi g.base := (TopCat.epi_iff_surjective _).mpr h
  exact (isIso_iff_isOpenImmersion_and_epi_base g).mpr ⟨inferInstance, inferInstance⟩

theorem isIso_ι_morphismRestrict (U W : X.Opens) (h : W ≤ U) : IsIso (U.ι ∣_ W) := by
  refine isIso_of_isOpenImmersion_of_surjective _ ?_
  rintro ⟨x, hx⟩
  refine ⟨⟨⟨x, h hx⟩, show U.ι ⟨x, h hx⟩ ∈ W from hx⟩, Subtype.ext ?_⟩
  rw [morphismRestrict_base_coe]
  rfl

theorem isIso_morphismRestrict_of_comp {Q : Scheme.{u}} (j : Q ⟶ X₁) [IsOpenImmersion j] (w : Q ⟶ X)
    (hw : j ≫ v = w) (W : X.Opens) (hW : IsIso (w ∣_ W)) (hcov : ∀ z : X₁, v z ∈ W → z ∈ Set.range j) :
    IsIso (v ∣_ W) := by
  subst hw
  let e := IsOpenImmersion.isoOfRangeEq (v ⁻¹ᵁ W).ι (((j ≫ v) ⁻¹ᵁ W).ι ≫ j) (by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · intro hz
      obtain ⟨q, rfl⟩ := hcov z hz
      exact ⟨⟨q, show (j ≫ v) q ∈ W by rwa [Scheme.Hom.comp_apply]⟩,
        by rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]⟩
    · rintro ⟨q, rfl⟩
      have hq : (j ≫ v) q.1 ∈ W := q.2
      rw [Scheme.Hom.comp_apply] at hq
      rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
      exact hq)
  have he : e.hom ≫ ((j ≫ v) ⁻¹ᵁ W).ι ≫ j = (v ⁻¹ᵁ W).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have : v ∣_ W = e.hom ≫ ((j ≫ v) ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι, ← Category.assoc _ j v,
      ← Category.assoc e.hom, ← Category.assoc e.hom, Category.assoc e.hom, he]
  rw [this]
  infer_instance

end Restrict

section Points

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem algebraMap_injective {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] (h : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R') :
    Function.Injective (algebraMap R R') := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  have hprime : (RingHom.ker (algebraMap R R')).IsPrime := RingHom.ker_isPrime _
  have hne' : RingHom.ker (algebraMap R R') ≠ ⊥ := fun h0 => hne (by
    have : r ∈ RingHom.ker (algebraMap R R') := hr
    rw [h0] at this; exact this)
  have hmax := hprime.isMaximal hne'
  have heq : RingHom.ker (algebraMap R R') = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hmax
  have : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = ⊥ := by
    rw [← heq, Ideal.map_eq_bot_iff_le_ker]
  rw [this] at h
  exact IsDiscreteValuationRing.not_a_field R' h.symm

theorem specMap_apply_ne_closedPoint {R' : Type u} [CommRing R'] (g : R →+* R')
    (hinj : Function.Injective g) (q : PrimeSpectrum R') (hq : q.asIdeal = ⊥) :
    (Spec.map (CommRingCat.ofHom g)) q ≠ IsLocalRing.closedPoint R := by
  intro h
  have h' := congrArg PrimeSpectrum.asIdeal h
  rw [Spec.map_apply] at h'
  change Ideal.comap g q.asIdeal = IsLocalRing.maximalIdeal R at h'
  rw [hq, Ideal.comap_bot_of_injective _ hinj] at h'
  exact IsDiscreteValuationRing.not_a_field R h'.symm

theorem range_subset_of_apply_closedPoint_mem {X : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
    {W : X.Opens} (x : Spec (CommRingCat.of R') ⟶ X)
    (hx : x (IsLocalRing.closedPoint R') ∈ W) : Set.range x ⊆ Set.range W.ι := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact ((IsLocalRing.specializes_closedPoint t).map x.continuous).mem_open W.isOpen hx

end Points

section Dictionary

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

theorem primeIdealOf_fromSpec (q : PrimeSpectrum Γ(X, U)) (hq : hU.fromSpec q ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q := by
  apply hU.fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf]

theorem fromSpec_mem (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨q, rfl⟩

theorem mem_iff_vanishingIdeal_le (Z : Set X) (hZ : IsClosed Z) (y : X) (hy : y ∈ U) :
    y ∈ Z ↔ PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Z}) ≤
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hset : (fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Z} = hU.fromSpec ⁻¹' Z := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      change hU.fromSpec (hU.primeIdealOf y) ∈ Z
      rw [IsAffineOpen.fromSpec_primeIdealOf]; exact hy
    · intro hq
      exact ⟨⟨hU.fromSpec q, fromSpec_mem hU q⟩, hq, primeIdealOf_fromSpec hU q _⟩
  rw [hset, ← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hc : IsClosed (hU.fromSpec ⁻¹' Z) := hZ.preimage hU.fromSpec.continuous
  erw [hc.closure_eq, Set.mem_preimage]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ Z
  rw [IsAffineOpen.fromSpec_primeIdealOf]

end Dictionary


end NeronStratumDilatation

