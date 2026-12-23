/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from S_NeronModelInfra_exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob fd90f3f09de1fabc2eb08fe31dcaaf103a3a514c.
Modified 2026-10-09: split the genuine ring, geometric support and gluing producers;
use narrow imports and ordinary namespaces. Mathematical hypotheses are retained.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,NOS_CLOSED_DILATATION_SOURCES.json}.
-/
import RequestProject.Reuse.AnthropicDilatationRingSupport
import RequestProject.Reuse.AnthropicDilatationGeometricSupport
import RequestProject.Reuse.AnthropicAffineDilatationLocalization
import RequestProject.Reuse.AnthropicAffineDilatationFiniteType
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
namespace NeronClosedDilatation
section Global

open AlgebraicGeometry.Scheme.AffineZariskiSite AffineDilatation

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (Y : Set X) (hY : IsClosed Y) (π : R)

abbrev idl (U : X.AffineZariskiSite) : Ideal Γ(X, U.1) := (idealY Y hY).ideal ⟨U.1, U.2⟩

abbrev objRing (U : X.AffineZariskiSite) : Type u := AffineDilatation.Ring (idl Y hY U) (sec f π U.1)

abbrev res {V U : X.AffineZariskiSite} (h : V ≤ U) : Γ(X, U.1) →+* Γ(X, V.1) :=
  (X.presheaf.map (homOfLE (toOpens_mono h)).op).hom

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem res_sec {V U : X.AffineZariskiSite} (h : V ≤ U) : res h (sec f π U.1) = sec f π V.1 :=
  map_sec f π _

theorem idl_map {V U : X.AffineZariskiSite} (h : V ≤ U) : (idl Y hY U).map (res h) = idl Y hY V :=
  (idealY Y hY).map_ideal (U := ⟨V.1, V.2⟩) (V := ⟨U.1, U.2⟩) (Scheme.AffineZariskiSite.toOpens_mono h)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem exists_transition {V U : X.AffineZariskiSite} (h : V ≤ U) :
    ∃ φ : objRing f Y hY π U →+* objRing f Y hY π V,
      φ.comp (algebraMap _ _) = (algebraMap _ (objRing f Y hY π V)).comp (res h) := by
  apply exists_ringHom
  · intro c c' hc
    rw [RingHom.comp_apply, res_sec] at hc
    exact mul_left_cancel_algebraMap _ _ hc
  · intro g hg
    have hg' : res h g ∈ idl Y hY V := by rw [← idl_map Y hY h]; exact Ideal.mem_map_of_mem _ hg
    exact ⟨divElem _ _ (res h g) hg', by
      rw [RingHom.comp_apply, RingHom.comp_apply, res_sec, algebraMap_mul_divElem]⟩

def transition {V U : X.AffineZariskiSite} (h : V ≤ U) : objRing f Y hY π U →+* objRing f Y hY π V :=
  (exists_transition f Y hY π h).choose

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_algebraMap {V U : X.AffineZariskiSite} (h : V ≤ U) (g : Γ(X, U.1)) :
    transition f Y hY π h (algebraMap _ _ g) = algebraMap _ _ (res h g) :=
  RingHom.congr_fun (exists_transition f Y hY π h).choose_spec g

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_unique {V U : X.AffineZariskiSite} (h : V ≤ U)
    (φ : objRing f Y hY π U →+* objRing f Y hY π V)
    (hφ : ∀ g, φ (algebraMap _ _ g) = algebraMap _ _ (res h g)) : φ = transition f Y hY π h := by
  apply ringHom_ext
  · intro g; rw [hφ, transition_algebraMap]
  · intro c c' hc
    rw [hφ, res_sec] at hc
    exact mul_left_cancel_algebraMap _ _ hc

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_refl (U : X.AffineZariskiSite) : transition f Y hY π (le_refl U) = RingHom.id _ := by
  symm; apply transition_unique
  intro g
  have : res (le_refl U) g = g := by
    change (X.presheaf.map (𝟙 (op U.1))).hom g = g
    rw [X.presheaf.map_id]; rfl
  rw [this]; rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem transition_trans {W V U : X.AffineZariskiSite} (h : W ≤ V) (h' : V ≤ U) :
    (transition f Y hY π h).comp (transition f Y hY π h') = transition f Y hY π (h.trans h') := by
  apply transition_unique
  intro g
  rw [RingHom.comp_apply, transition_algebraMap, transition_algebraMap]
  congr 1
  change ((X.presheaf.map (homOfLE _).op) ≫ X.presheaf.map (homOfLE _).op).hom g = _
  rw [← Functor.map_comp, ← op_comp, homOfLE_comp]

def diagram : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (objRing f Y hY π (unop U))
  map {U V} i := CommRingCat.ofHom (transition f Y hY π i.unop.le)
  map_id U := by
    ext1
    exact transition_refl f Y hY π (unop U)
  map_comp {U V W} i j := by
    ext1
    exact (transition_trans f Y hY π j.unop.le i.unop.le).symm

def toDiagram : (toOpensFunctor X).op ⋙ X.presheaf ⟶ diagram f Y hY π where
  app U := CommRingCat.ofHom (algebraMap Γ(X, (unop U).1) (objRing f Y hY π (unop U)))
  naturality {U V} i := by
    ext g
    exact (transition_algebraMap f Y hY π i.unop.le g).symm

variable {π}
variable (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
variable (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R)
include hπ hYs

theorem sec_mem_idl (U : X.AffineZariskiSite) : sec f π U.1 ∈ idl Y hY U :=
  sec_mem_ideal f U.2 Y hY hYs hπ

theorem coequifibered : (toDiagram f Y hY π).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  change @IsLocalization.Away (objRing f Y hY π U) _ (algebraMap Γ(X, U.1) (objRing f Y hY π U) r)
    (objRing f Y hY π (U.basicOpen r)) _ (transition f Y hY π (U.basicOpen_le r)).toAlgebra
  haveI : IsLocalization.Away r Γ(X, X.basicOpen r) := U.2.isLocalization_basicOpen r
  obtain ⟨φ, hφ⟩ := AffineDilatation.exists_algHom_isLocalization_map (idl Y hY U) (sec f π U.1)
    (sec_mem_idl f Y hY hπ hYs U) (Submonoid.powers r) Γ(X, X.basicOpen r)
  have hI : (idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)) = idl Y hY (U.basicOpen r) :=
    (idealY Y hY).map_ideal_basicOpen ⟨U.1, U.2⟩ r
  have ha : algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1) = sec f π (U.basicOpen r).1 :=
    map_sec f π _
  obtain ⟨e⟩ := nonempty_algEquiv_of_eq (A := Γ(X, X.basicOpen r)) hI ha
  have key : transition f Y hY π (U.basicOpen_le r) = e.toRingEquiv.toRingHom.comp φ.toRingHom := by
    symm
    apply transition_unique
    intro g
    change e (φ (algebraMap _ _ g)) = _
    rw [φ.commutes g, IsScalarTower.algebraMap_apply Γ(X, U.1) Γ(X, X.basicOpen r) _ g, e.commutes]
    rfl
  rw [key]
  letI : Algebra (objRing f Y hY π U)
      (AffineDilatation.Ring ((idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)))
        (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1))) := φ.toRingHom.toAlgebra
  letI : Algebra (objRing f Y hY π U) (objRing f Y hY π (U.basicOpen r)) :=
    (e.toRingEquiv.toRingHom.comp φ.toRingHom).toAlgebra
  have hM : Algebra.algebraMapSubmonoid (objRing f Y hY π U) (Submonoid.powers r) =
      Submonoid.powers (algebraMap Γ(X, U.1) (objRing f Y hY π U) r) := Submonoid.map_powers _ _
  haveI : IsLocalization (Submonoid.powers (algebraMap Γ(X, U.1) (objRing f Y hY π U) r))
      (AffineDilatation.Ring ((idl Y hY U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)))
        (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (sec f π U.1))) := hM ▸ hφ
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (algebraMap Γ(X, U.1) (objRing f Y hY π U) r))
    (AlgEquiv.ofCommutes (e.toRingEquiv) (fun x => rfl))

def glueData : (directedCover X).RelativeGluingData :=
  relativeGluingData (coequifibered f Y hY hπ hYs)

scoped instance : ((glueData f Y hY hπ hYs).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def D : Scheme.{u} := (glueData f Y hY hπ hYs).glued

def p : D f Y hY hπ hYs ⟶ X := (glueData f Y hY hπ hYs).toBase

def chart (U : X.AffineZariskiSite) : Spec (CommRingCat.of (objRing f Y hY π U)) ⟶ D f Y hY hπ hYs :=
  (glueData f Y hY hπ hYs).cover.f U

scoped instance (U : X.AffineZariskiSite) : IsOpenImmersion (chart f Y hY hπ hYs U) :=
  (glueData f Y hY hπ hYs).cover.map_prop U

theorem chart_def (U : X.AffineZariskiSite) :
    chart f Y hY hπ hYs U = colimit.ι (glueData f Y hY hπ hYs).functor U := rfl

theorem chart_p (U : X.AffineZariskiSite) :
    chart f Y hY hπ hYs U ≫ p f Y hY hπ hYs =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫ U.2.fromSpec := by
  exact colimit.ι_desc _ _

theorem preimage_p (U : X.AffineZariskiSite) :
    p f Y hY hπ hYs ⁻¹ᵁ U.1 = (chart f Y hY hπ hYs U).opensRange := by
  ext1
  rw [Scheme.Hom.coe_opensRange]
  have h := (glueData f Y hY hπ hYs).preimage_toBase_eq_range_ι U
  change (p f Y hY hπ hYs) ⁻¹' Set.range (U.1.ι) = Set.range (chart f Y hY hπ hYs U) at h
  rw [Scheme.Opens.range_ι] at h
  exact h

theorem isPullback_chart (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫ U.2.isoSpec.inv)
      (chart f Y hY hπ hYs U) U.1.ι (p f Y hY hπ hYs) :=
  (glueData f Y hY hπ hYs).isPullback_natTrans_ι_toBase U

theorem restrict_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (U : X.AffineZariskiSite) :
    P (p f Y hY hπ hYs ∣_ U.1) ↔
      P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U)))) := by
  have h₁ := isPullback_chart f Y hY hπ hYs U
  have h₂ := isPullback_morphismRestrict (p f Y hY hπ hYs) U.1
  let e := h₂.isoIsPullback _ _ h₁
  have he : e.hom ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) ≫
      U.2.isoSpec.inv) = p f Y hY hπ hYs ∣_ U.1 := h₂.isoIsPullback_hom_fst _ _ h₁
  rw [← he, ← Category.assoc, P.cancel_right_of_respectsIso, P.cancel_left_of_respectsIso]

scoped instance isAffineHom_p : IsAffineHom (p f Y hY hπ hYs) := by
  refine ⟨fun U hU => ?_⟩
  rw [preimage_p f Y hY hπ hYs ⟨U, hU⟩]
  exact isAffineOpen_opensRange _

theorem locallyOfFiniteType_p [LocallyOfFiniteType f] : LocallyOfFiniteType (p f Y hY hπ hYs) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFiniteType) (fun U : X.affineOpens => U.1)
    (iSup_affineOpens_eq_top X) fun U => (restrict_iff f Y hY hπ hYs _ ⟨U.1, U.2⟩).mpr ?_
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap Γ(X, U.1) (objRing f Y hY π ⟨U.1, U.2⟩)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact AffineDilatation.finiteType_of_fg _ _ (IsNoetherian.noetherian _)

omit hYs in
theorem isUnit_sec {U : X.Opens} (hU : ∀ x ∈ U, f x ≠ IsLocalRing.closedPoint R) : IsUnit (sec f π U) := by
  have hle : U ≤ X.basicOpen (secTop f π) := fun x hx => (mem_basicOpen_secTop_iff' f hπ x).mpr (hU x hx)
  have h1 : IsUnit (sec f π (X.basicOpen (secTop f π))) := RingedSpace.isUnit_res_basicOpen _ _
  have h2 := h1.map (X.presheaf.map (homOfLE hle).op).hom
  rwa [map_sec] at h2

theorem isIso_restrict_affine (U : X.AffineZariskiSite) (hU : ∀ x ∈ U.1, f x ≠ IsLocalRing.closedPoint R) :
    IsIso (p f Y hY hπ hYs ∣_ U.1) := by
  refine (restrict_iff f Y hY hπ hYs (MorphismProperty.isomorphisms Scheme.{u}) U).mpr ?_
  have hb := algebraMap_bijective_of_isUnit (idl Y hY U) (isUnit_sec f hπ hU)
  change IsIso (Spec.map (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom)
  infer_instance

theorem isIso_restrict (W : X.Opens) (hW : ∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) :
    IsIso (p f Y hY hπ hYs ∣_ W) := by
  have hcov : ⨆ U : {U : X.affineOpens // U.1 ≤ W}, W.ι ⁻¹ᵁ U.1.1 = ⊤ := by
    rw [← top_le_iff]
    rintro w -
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open w.2 W.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hwU⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u}) _ hcov ?_
  intro U
  have hUeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ U.1.1) = U.1.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr U.2]
  rw [(MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ hUeq)]
  exact isIso_restrict_affine f Y hY hπ hYs ⟨U.1.1, U.1.2⟩ (fun x hx => hW x (U.2 hx))

theorem apply_mem (d : D f Y hY hπ hYs) (hd : f (p f Y hY hπ hYs d) = IsLocalRing.closedPoint R) :
    p f Y hY hπ hYs d ∈ Y := by
  obtain ⟨U, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (glueData f Y hY hπ hYs).functor d
  change f (p f Y hY hπ hYs (chart f Y hY hπ hYs U z)) = _ at hd
  change p f Y hY hπ hYs (chart f Y hY hπ hYs U z) ∈ Y
  have h1 : p f Y hY hπ hYs (chart f Y hY hπ hYs U z) =
      U.2.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) z) := by
    rw [← Scheme.Hom.comp_apply, chart_p, Scheme.Hom.comp_apply]
    all_goals rfl
  rw [h1] at hd ⊢
  set q := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (objRing f Y hY π U))) z with hq
  have hyU := fromSpec_mem U.2 q
  rw [← sec_mem_asIdeal_iff f U.2 hπ _ hyU, primeIdealOf_fromSpec] at hd
  rw [mem_iff_ideal_le U.2 Y hY _ hyU, primeIdealOf_fromSpec]
  intro g hg
  have hq' : q.asIdeal = Ideal.comap (algebraMap Γ(X, U.1) (objRing f Y hY π U)) z.asIdeal := by
    rw [hq, Spec.map_apply]; rfl
  rw [hq'] at hd ⊢
  change (algebraMap Γ(X, U.1) (objRing f Y hY π U)) (sec f π U.1) ∈ z.asIdeal at hd
  change (algebraMap Γ(X, U.1) (objRing f Y hY π U)) g ∈ z.asIdeal
  have hmul : (algebraMap Γ(X, U.1) (objRing f Y hY π U)) g =
      (algebraMap Γ(X, U.1) (objRing f Y hY π U)) (sec f π U.1) * divElem (idl Y hY U) (sec f π U.1) g hg :=
    (algebraMap_mul_divElem _ _ g hg).symm
  rw [hmul]
  exact z.asIdeal.mul_mem_right _ hd

omit hπ hYs in

theorem exists_specIso {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B]
    [Algebra A B'] (E : B ≃+* B') (hE : E.toRingHom.comp (algebraMap A B) = algebraMap A B') :
    ∃ e : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of B'),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B')) = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  refine ⟨Scheme.Spec.mapIso E.symm.toCommRingCatIso.op, ?_⟩
  change Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  rw [← hE]
  ext x
  simp

theorem exists_chartIso (U : X.Opens) (hU : IsAffineOpen U) (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    ∃ e : (↑(p f Y hY hπ hYs ⁻¹ᵁ U) : Scheme.{u}) ≅
        Spec (CommRingCat.of (AffineDilatation.Ring
          (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
          ((X.presheaf.map (homOfLE le_top).op).hom
            (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ϖ))))),
      (p f Y hY hπ hYs ⁻¹ᵁ U).ι ≫ p f Y hY hπ hYs = e.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
          (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
          ((X.presheaf.map (homOfLE le_top).op).hom
            (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ϖ)))))) ≫ hU.fromSpec := by
  let U' : X.AffineZariskiSite := ⟨U, hU⟩

  let e₁ : (↑(p f Y hY hπ hYs ⁻¹ᵁ U) : Scheme.{u}) ≅ Spec (CommRingCat.of (objRing f Y hY π U')) :=
    IsOpenImmersion.isoOfRangeEq (p f Y hY hπ hYs ⁻¹ᵁ U).ι (chart f Y hY hπ hYs U') (by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange]
      exact congrArg SetLike.coe (preimage_p f Y hY hπ hYs U'))
  have he₁ : e₁.hom ≫ chart f Y hY hπ hYs U' = (p f Y hY hπ hYs ⁻¹ᵁ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

  have hassoc : Associated π ϖ := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hπ, ← hϖ]
  obtain ⟨u, hu⟩ := hassoc
  have hb : sec f ϖ U = (Units.map (toSec f U).toMonoidHom u : Γ(X, U)ˣ) * sec f π U := by
    rw [← toSec_apply, ← toSec_apply, ← hu, map_mul, mul_comm]; rfl
  obtain ⟨e', he'⟩ := exists_ringEquiv_of_eq_unit_mul (idl Y hY U') (sec f π U) (sec f ϖ U) _ hb
    (sec_mem_idl f Y hY hπ hYs U')
  obtain ⟨e'', he''⟩ := exists_ringEquiv_of_eq (A := Γ(X, U)) (a := sec f ϖ U) (a' := sec f ϖ U)
    (vanishingIdeal_image_eq hU Y hY).symm rfl
  let E : objRing f Y hY π U' ≃+* AffineDilatation.Ring
      (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
      (sec f ϖ U) := e'.trans e''
  have hE : E.toRingHom.comp (algebraMap Γ(X, U) (objRing f Y hY π U')) = algebraMap _ _ := by
    have hEt : E.toRingHom = e''.toRingHom.comp e'.toRingHom := RingHom.ext fun x => rfl
    rw [hEt, RingHom.comp_assoc, he', he'']
  obtain ⟨e₂, he₂⟩ := exists_specIso (A := Γ(X, U)) E hE
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  rw [← he₁, Category.assoc, chart_p, Iso.trans_hom, Category.assoc]
  exact congrArg (e₁.hom ≫ ·)
    ((congrArg (· ≫ hU.fromSpec) he₂).symm.trans (Category.assoc _ _ _))

end Global


end NeronClosedDilatation

open scoped NeronClosedDilatation

theorem NeronModelInfra.exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (Y : Set X) (hY : IsClosed Y) (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R) :
    ∃ (D : Scheme.{u}) (p : D ⟶ X),
      IsAffineHom p ∧ LocallyOfFiniteType p ∧
      (∀ W : X.Opens, (∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) → IsIso (p ∣_ W)) ∧
      (∀ d : D, f (p d) = IsLocalRing.closedPoint R → p d ∈ Y) ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U) (π : R),
        IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ e : (↑(p ⁻¹ᵁ U) : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π))))),
          (p ⁻¹ᵁ U).ι ≫ p = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫ hU.fromSpec) := by
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : IsLocalRing.maximalIdeal R = Ideal.span {π} := hπirr.maximalIdeal_eq
  exact ⟨_, NeronClosedDilatation.p f Y hY hπ hYs, inferInstance,
    NeronClosedDilatation.locallyOfFiniteType_p f Y hY hπ hYs, NeronClosedDilatation.isIso_restrict f Y hY hπ hYs,
    NeronClosedDilatation.apply_mem f Y hY hπ hYs, NeronClosedDilatation.exists_chartIso f Y hY hπ hYs⟩

