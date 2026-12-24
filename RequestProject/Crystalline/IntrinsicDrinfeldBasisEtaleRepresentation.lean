/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from the affine representability proof at upstream commit
6e837e75355538c7f80bab5b956861e86c4eacc2, already retained in
RequestProject/Reuse/AnthropicDrinfeldBasisRepresentation.lean.
Modified 2026-10-09: use the literal intrinsic pair/basis scheme and its proved
clopen identification to produce a finite étale algebra for the same functor.
-/
import RequestProject.Crystalline.IntrinsicDrinfeldBasisEtale

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open AnthropicBasisRepresentationAux

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- A finite étale algebra representing the genuine intrinsic basis functor. -/
theorem exists_finiteEtale_represents_isDrinfeldBasisOver
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (q : ℕ) (hq : 2 ≤ q)
    [IsFinite (G.torsion q).hom] [Etale (G.torsion q).hom] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Module.Finite R C)
      (_ : Algebra.Etale R C)
      (Pu Qu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) G.hom)
      (_ : G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R C))) Pu Qu),
      ∀ (T : Type u) [CommRing T] [Algebra R T]
        (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) G.hom),
        G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R T))) P Q ↔
          ∃! ψ : C →ₐ[R] T,
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Pu.1 = P.1 ∧
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Qu.1 = Q.1 := by
  classical
  let f := G.hom
  let X := G.torsionPairCarrier q
  let t₀ := G.torsionPairStruct q
  let P₀ := G.torsionPairLeft q
  let Q₀ := G.torsionPairRight q
  let J := G.torsionPairBasisIdeal q
  have hJ : ∀ {T : Scheme.{u}} (v : T ⟶ X), J.comap v = ⊥ ↔
      G.IsDrinfeldBasisOver q (v ≫ t₀)
        (schemeHomOverComp v rfl P₀) (schemeHomOverComp v rfl Q₀) :=
    G.torsionPairBasisIdeal_comap_eq_bot_iff q
  haveI : IsFinite (J.subschemeι ≫ t₀) :=
    G.intrinsicBasisScheme_finite q
  haveI : Etale (J.subschemeι ≫ t₀) :=
    G.intrinsicBasisScheme_etale q
  haveI : IsAffine J.subscheme := G.intrinsicBasisScheme_affine q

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

  have hEtaleC : Algebra.Etale R C := by
    haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
      rw [hstr]
      infer_instance
    exact RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Etale)
        (φ := CommRingCat.ofHom (algebraMap R C))).mp inferInstance)

  let Pu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f :=
    ⟨(Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1, by rw [Category.assoc, P₀.2, hstr, Category.assoc]⟩
  let Qu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f :=
    ⟨(Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1, by rw [Category.assoc, Q₀.2, hstr, Category.assoc]⟩
  have hPu : G.IsDrinfeldBasisOver q (Spec.map (CommRingCat.ofHom (algebraMap R C))) Pu Qu := by
    have h := (hJ (Y.isoSpec.inv ≫ J.subschemeι)).mp (comap_comp_subschemeι_eq_bot J _)
    exact (isDrinfeldBasisOver_congr G.toAnthropicRelativeGroupLaw q (by rw [hstr, Category.assoc])
      (schemeHomOverComp (Y.isoSpec.inv ≫ J.subschemeι) rfl P₀)
      (schemeHomOverComp (Y.isoSpec.inv ≫ J.subschemeι) rfl Q₀) Pu Qu rfl rfl).mp h
  refine ⟨C, inferInstance, inferInstance, hfinC, hEtaleC, Pu, Qu, hPu, ?_⟩
  intro T _ _ P Q

  have hPstr : ∀ (p : Spec (CommRingCat.of T) ⟶ G.torsionCarrier q)
      (P' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f),
      p ≫ G.torsionIncl q = P'.1 →
      p ≫ (G.torsion q).hom = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    intro p P' hp
    change p ≫ G.torsionStruct q = _
    rw [← G.torsionIncl_comp_hom q, ← Category.assoc, hp, P'.2]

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
    obtain ⟨hP, hQ⟩ := hPQ.generators_pow_eq_one G _ hq
    let p : Spec (CommRingCat.of T) ⟶ G.torsionCarrier q :=
      pullback.lift P.1 (Spec.map (CommRingCat.ofHom (algebraMap R T)))
        ((G.section_pow_eq_one_iff _ P q).mp hP)
    let p' : Spec (CommRingCat.of T) ⟶ G.torsionCarrier q :=
      pullback.lift Q.1 (Spec.map (CommRingCat.ofHom (algebraMap R T)))
        ((G.section_pow_eq_one_iff _ Q q).mp hQ)
    have hp : p ≫ G.torsionIncl q = P.1 := pullback.lift_fst _ _ _
    have hp' : p' ≫ G.torsionIncl q = Q.1 := pullback.lift_fst _ _ _
    have hpp : p ≫ (G.torsion q).hom = p' ≫ (G.torsion q).hom := by
      rw [hPstr p P hp, hPstr p' Q hp']
    let u : Spec (CommRingCat.of T) ⟶ X := pullback.lift p p' hpp
    have huP : u ≫ P₀.1 = P.1 := by
      change pullback.lift p p' hpp ≫ (pullback.fst _ _ ≫ _) = P.1
      rw [pullback.lift_fst_assoc, hp]
    have huQ : u ≫ Q₀.1 = Q.1 := by
      change pullback.lift p p' hpp ≫ (pullback.snd _ _ ≫ _) = Q.1
      rw [pullback.lift_snd_assoc, hp']
    have hut : u ≫ t₀ = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      change pullback.lift p p' hpp ≫ (pullback.fst _ _ ≫ (G.torsion q).hom) = _
      rw [pullback.lift_fst_assoc, hPstr p P hp]
    have hJu : J.comap u = ⊥ := by
      rw [hJ u]
      exact (isDrinfeldBasisOver_congr G.toAnthropicRelativeGroupLaw q hut.symm P Q (schemeHomOverComp u rfl P₀)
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
        · rw [← cancel_mono (G.torsionIncl q)]
          change _ = u ≫ P₀.1
          rw [huP, ← h1']
          change _ = Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1)
          simp only [Category.assoc]
          rfl
        · rw [← cancel_mono (G.torsionIncl q)]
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
    refine (isDrinfeldBasisOver_congr G.toAnthropicRelativeGroupLaw q hut (schemeHomOverComp (v ≫ J.subschemeι) rfl P₀)
      (schemeHomOverComp (v ≫ J.subschemeι) rfl Q₀) P Q ?_ ?_).mp h
    · change (v ≫ J.subschemeι) ≫ P₀.1 = P.1
      rw [← h1]; change _ = Spec.map _ ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ P₀.1); simp only [v, Category.assoc]
    · change (v ≫ J.subschemeι) ≫ Q₀.1 = Q.1
      rw [← h2]; change _ = Spec.map _ ≫ ((Y.isoSpec.inv ≫ J.subschemeι) ≫ Q₀.1); simp only [v, Category.assoc]

end VasiuICM.CommGroupSchemeOver
