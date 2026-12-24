/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_WeierstrassProjModel_RelativeGroupLaw_exists_moduleFinite_represents_isDrinfeldBasisOver_of_two_le.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: constructed the finite representing algebra on the actual relative-group carrier. Model-specific geometry is replaced by smooth dimension one and finite/flat/finite-presentation of the actual kernel; no assumed representability package is introduced.
-/
import RequestProject.Reuse.AnthropicDrinfeldBasisEqualizer
import RequestProject.Reuse.AnthropicDrinfeldBasisKernel

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AnthropicBasisRepresentationAux

theorem isDrinfeldBasisOver_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t')
    (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f)
    (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    G.IsDrinfeldBasisOver q t P Q ↔ G.IsDrinfeldBasisOver q t' P' Q' := by
  subst h
  obtain ⟨P, _⟩ := P; obtain ⟨P', _⟩ := P'; obtain ⟨Q, _⟩ := Q; obtain ⟨Q', _⟩ := Q'
  simp only at hP hQ
  subst hP; subst hQ
  rfl

theorem comap_comp_subschemeι_eq_bot {X T : Scheme.{u}} (J : X.IdealSheafData) (v : T ⟶ J.subscheme) :
    J.comap (v ≫ J.subschemeι) = ⊥ := by
  have h0 : J.comap J.subschemeι = ⊥ := by
    rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [Scheme.IdealSheafData.comap_comp, h0]
  exact (Scheme.IdealSheafData.map_gc v).l_bot

theorem exists_fac_of_comap_eq_bot {X T : Scheme.{u}} (J : X.IdealSheafData) (u : T ⟶ X)
    (hu : J.comap u = ⊥) : ∃ v : T ⟶ J.subscheme, v ≫ J.subschemeι = u := by
  have hle : J ≤ u.ker := by
    rw [← Scheme.IdealSheafData.map_bot u, Scheme.IdealSheafData.le_map_iff_comap_le, hu]
  exact ⟨u.toImage ≫ Scheme.IdealSheafData.inclusion hle, by
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]⟩

end AnthropicBasisRepresentationAux

open AnthropicBasisRepresentationAux in
set_option maxHeartbeats 200000 in
theorem GoodReductionJacobian.RelativeGroupLaw.exists_moduleFinite_represents_isDrinfeldBasisOver_of_two_le
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (G : RelativeGroupLaw R f) (q : ℕ) (hq : 2 ≤ q)
    [IsFinite (G.schemeKerStr q)] [Flat (G.schemeKerStr q)]
    [LocallyOfFinitePresentation (G.schemeKerStr q)] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Module.Finite R C)
      (Pu Qu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f)
      (_ : G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R C))) Pu Qu),
      ∀ (T : Type u) [CommRing T] [Algebra R T]
        (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f),
        G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R T))) P Q ↔
          ∃! ψ : C →ₐ[R] T,
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Pu.1 = P.1 ∧
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Qu.1 = Q.1 := by
  classical
  have hKfin : IsFinite (G.schemeKerStr q) := inferInstance

  have hκstr : pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1 ≫ f = G.schemeKerStr q := by
    have h1 := pullback.condition (f := G.schemeNsmul q) (g := (G.one (𝟙 _)).1)
    have h2 := congrArg (· ≫ f) h1
    simp only [Category.assoc, RelativeGroupLaw.schemeNsmul_over] at h2
    rw [h2, (G.one (𝟙 _)).2, Category.comp_id]
  haveI : IsClosedImmersion (G.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
    have : IsClosedImmersion ((G.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
      rw [(G.one (𝟙 _)).2]; infer_instance
    exact IsClosedImmersion.of_comp (g := f) _
  haveI hκmono : Mono (pullback.fst (G.schemeNsmul q) (G.one (𝟙 (Spec (CommRingCat.of R)))).1) := by
    infer_instance

  haveI := hKfin
  let X := pullback (G.schemeKerStr q) (G.schemeKerStr q)
  let t₀ : X ⟶ Spec (CommRingCat.of R) := pullback.fst (G.schemeKerStr q) (G.schemeKerStr q) ≫ G.schemeKerStr q
  let P₀ : SchemeHomOver t₀ f :=
    ⟨pullback.fst (G.schemeKerStr q) (G.schemeKerStr q) ≫ pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1, by
      simp only [t₀, Category.assoc, hκstr]⟩
  let Q₀ : SchemeHomOver t₀ f :=
    ⟨pullback.snd (G.schemeKerStr q) (G.schemeKerStr q) ≫ pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1, by
      simp only [t₀, Category.assoc, hκstr, pullback.condition]⟩
  obtain ⟨J, hJ⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_idealSheafData_comap_eq_bot_iff_isDrinfeldBasisOver
    G q t₀ P₀ Q₀

  haveI : IsFinite t₀ := by simp only [t₀]; infer_instance
  haveI : IsAffine X := isAffine_of_isAffineHom t₀
  haveI : IsFinite (J.subschemeι ≫ t₀) := inferInstance
  haveI : IsAffine J.subscheme := isAffine_of_isAffineHom (J.subschemeι ≫ t₀)

  let C : Type u := Γ(J.subscheme, ⊤)
  let φ₀ : R →+* C := ((J.subschemeι ≫ t₀).appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R C := φ₀.toAlgebra
  have hfinC : Module.Finite R C := by
    have h1 : ((J.subschemeι ≫ t₀).appTop).hom.Finite := Scheme.Hom.finite_appTop _
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2
    have : φ₀.Finite := h1.comp h2
    exact this

  let Y := J.subscheme
  have hstr : Spec.map (CommRingCat.ofHom (algebraMap R C)) = Y.isoSpec.inv ≫ J.subschemeι ≫ t₀ := by
    change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (J.subschemeι ≫ t₀).appTop) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]

  let Pu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f :=
    ⟨(Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1, by rw [Category.assoc, P₀.2, hstr, Category.assoc]⟩
  let Qu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f :=
    ⟨(Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1, by rw [Category.assoc, Q₀.2, hstr, Category.assoc]⟩
  have hPu : G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R C))) Pu Qu := by
    have h := (hJ (Y.isoSpec.inv ≫ J.subschemeι)).mp (comap_comp_subschemeι_eq_bot J _)
    exact (isDrinfeldBasisOver_congr G q (by rw [hstr, Category.assoc])
      (schemeHomOverComp (Y.isoSpec.inv ≫ J.subschemeι) rfl P₀)
      (schemeHomOverComp (Y.isoSpec.inv ≫ J.subschemeι) rfl Q₀) Pu Qu rfl rfl).mp h
  refine ⟨C, inferInstance, inferInstance, hfinC, Pu, Qu, hPu, ?_⟩
  intro T _ _ P Q

  have hPstr : ∀ (p : Spec (CommRingCat.of T) ⟶ G.schemeKer q)
      (P' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f),
      p ≫ pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1 = P'.1 →
      p ≫ G.schemeKerStr q = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    intro p P' hp
    rw [← hκstr, ← Category.assoc, hp, P'.2]

  have key : ∀ v : Spec (CommRingCat.of T) ⟶ Y, v ≫ J.subschemeι ≫ t₀ = Spec.map (CommRingCat.ofHom (algebraMap R T)) →
      ∃ ψ : C →ₐ[R] T, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.isoSpec.inv = v := by
    intro v hv
    let ψ₀ : C →+* T := (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom.comp (v.appTop).hom
    have hψ₀ : Spec.map (CommRingCat.ofHom ψ₀) ≫ Y.isoSpec.inv = v := by
      change Spec.map (v.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom) ≫ Y.isoSpec.inv = v
      rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality, ← Scheme.isoSpec_Spec_hom,
        Iso.hom_inv_id_assoc]
    have hcomm : ∀ r : R, ψ₀ (algebraMap R C r) = algebraMap R T r := by
      intro r
      have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R T))
      have e2 : (Spec.map (CommRingCat.ofHom (algebraMap R T))).appTop =
          (J.subschemeι ≫ t₀).appTop ≫ v.appTop := by
        rw [← Scheme.Hom.comp_appTop, hv]
      have h3 := congrArg (fun g : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of T =>
        g.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) nat
      rw [e2] at h3
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
      have h4 : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) = r := by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, RingHom.id_apply]
      rw [h4] at h3
      exact h3
    exact ⟨{ toRingHom := ψ₀, commutes' := hcomm }, hψ₀⟩
  constructor
  · intro hPQ
    obtain ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ :=
      GoodReductionJacobian.RelativeGroupLaw.IsDrinfeldBasisOver.exists_comp_fst_schemeKer_eq G hq hPQ
    have hpp : p ≫ G.schemeKerStr q = p' ≫ G.schemeKerStr q := by
      rw [hPstr p P hp, hPstr p' Q hp']
    let u : Spec (CommRingCat.of T) ⟶ X := pullback.lift p p' hpp
    have huP : u ≫ P₀.1 = P.1 := by
      change pullback.lift p p' hpp ≫ (pullback.fst _ _ ≫ _) = P.1
      rw [pullback.lift_fst_assoc, hp]
    have huQ : u ≫ Q₀.1 = Q.1 := by
      change pullback.lift p p' hpp ≫ (pullback.snd _ _ ≫ _) = Q.1
      rw [pullback.lift_snd_assoc, hp']
    have hut : u ≫ t₀ = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      change pullback.lift p p' hpp ≫ (pullback.fst _ _ ≫ G.schemeKerStr q) = _
      rw [pullback.lift_fst_assoc, hPstr p P hp]
    have hJu : J.comap u = ⊥ := by
      rw [hJ u]
      exact (isDrinfeldBasisOver_congr G q hut.symm P Q (schemeHomOverComp u rfl P₀)
        (schemeHomOverComp u rfl Q₀) huP.symm huQ.symm).mp hPQ
    obtain ⟨v, hv⟩ := exists_fac_of_comap_eq_bot J u hJu
    have hvt : v ≫ J.subschemeι ≫ t₀ = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      rw [← Category.assoc, hv, hut]
    obtain ⟨ψ, hψ⟩ := key v hvt
    refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
    · change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1) = P.1
      rw [← huP, ← hv, ← hψ]; simp only [Category.assoc]
    · change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1) = Q.1
      rw [← huQ, ← hv, ← hψ]; simp only [Category.assoc]
    · intro ψ' ⟨h1', h2'⟩
      have hv' : (Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ Y.isoSpec.inv) ≫ J.subschemeι = u := by
        apply pullback.hom_ext
        · rw [← cancel_mono (pullback.fst (G.schemeNsmul q) (G.one (𝟙 (Spec (CommRingCat.of R)))).1)]
          change _ = u ≫ P₀.1
          rw [huP, ← h1']
          change _ = Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1)
          simp only [Category.assoc]
          rfl
        · rw [← cancel_mono (pullback.fst (G.schemeNsmul q) (G.one (𝟙 (Spec (CommRingCat.of R)))).1)]
          change _ = u ≫ Q₀.1
          rw [huQ, ← h2']
          change _ = Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1)
          simp only [Category.assoc]
          rfl
      rw [← hv] at hv'
      have hvv : Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ Y.isoSpec.inv = v := (cancel_mono J.subschemeι).mp hv'
      rw [← hψ, cancel_mono] at hvv
      have := Spec.map_injective hvv
      apply AlgHom.ext
      intro c
      exact congrArg (fun f : CommRingCat.of C ⟶ CommRingCat.of T => f.hom c) this
  · rintro ⟨ψ, ⟨h1, h2⟩, -⟩
    let v : Spec (CommRingCat.of T) ⟶ Y := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.isoSpec.inv
    have hJu : J.comap (v ≫ J.subschemeι) = ⊥ := comap_comp_subschemeι_eq_bot J v
    have h := (hJ (v ≫ J.subschemeι)).mp hJu
    have hut : (v ≫ J.subschemeι) ≫ t₀ = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      change ((Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Y.isoSpec.inv) ≫ J.subschemeι) ≫ t₀ = _
      simp only [Category.assoc]
      rw [← hstr, ← Spec.map_comp]
      congr 1
      ext r
      change ψ.toRingHom (algebraMap R C r) = algebraMap R T r
      exact ψ.commutes r
    refine (isDrinfeldBasisOver_congr G q hut (schemeHomOverComp (v ≫ J.subschemeι) rfl P₀)
      (schemeHomOverComp (v ≫ J.subschemeι) rfl Q₀) P Q ?_ ?_).mp h
    · change (v ≫ J.subschemeι) ≫ P₀.1 = P.1
      rw [← h1]; change _ = Spec.map _ ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1); simp only [v, Category.assoc]
    · change (v ≫ J.subschemeι) ≫ Q₀.1 = Q.1
      rw [← h2]; change _ = Spec.map _ ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1); simp only [v, Category.assoc]
