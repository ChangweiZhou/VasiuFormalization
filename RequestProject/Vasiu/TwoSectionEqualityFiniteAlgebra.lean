import RequestProject.Vasiu.TwoSectionEqualityClosedCut

/-! Affine realization of the actual two-section equality cut as a finite
algebra over the ORIGINAL parameter algebra C. Its universal property is
stated on all scheme tests, not only residue-field points. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.SectionEqualityCut
variable {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
variable (C : Type u) [CommRing C]

theorem exists_finiteAlgebra_twoSectionEquality
    (P P' Q Q' : Spec (CommRingCat.of C) ⟶ X)
    (hP : P ≫ f = P' ≫ f) (hQ : Q ≫ f = Q' ≫ f) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra C D) (_ : Module.Finite C D),
      (Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ P =
        Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ P') ∧
      (Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ Q =
        Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ Q') ∧
      ∀ (Z : Scheme.{u}) (u : Z ⟶ Spec (CommRingCat.of C)),
        (u ≫ P = u ≫ P' ∧ u ≫ Q = u ≫ Q') ↔
          ∃! l : Z ⟶ Spec (CommRingCat.of D),
            l ≫ Spec.map (CommRingCat.ofHom (algebraMap C D)) = u := by
  let J := twoEqualityIdeal f P P' Q Q' hP hQ
  let Y := J.subscheme
  letI : IsFinite J.subschemeι := inferInstance
  letI : IsAffine Y := isAffine_of_isAffineHom J.subschemeι
  let D : Type u := Γ(Y, ⊤)
  let φ₀ : C →+* D := J.subschemeι.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom
  letI : Algebra C D := φ₀.toAlgebra
  have hfin : Module.Finite C D := by
    have h1 : J.subschemeι.appTop.hom.Finite := Scheme.Hom.finite_appTop _
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv).2
    exact h1.comp h2
  have hstr : Spec.map (CommRingCat.ofHom (algebraMap C D)) =
      Y.isoSpec.inv ≫ J.subschemeι := by
    change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫ J.subschemeι.appTop) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]
  have hcut : J.subschemeι ≫ P = J.subschemeι ≫ P' ∧
      J.subschemeι ≫ Q = J.subschemeι ≫ Q' := by
    apply (twoEqualityIdeal_comap_eq_bot_iff f P P' Q Q' hP hQ J.subschemeι).mp
    simpa only [Category.id_comp] using!
      AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot J (𝟙 Y)
  have hPD : Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ P =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ P' := by
    rw [hstr, Category.assoc, Category.assoc, hcut.1]
  have hQD : Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ Q =
      Spec.map (CommRingCat.ofHom (algebraMap C D)) ≫ Q' := by
    rw [hstr, Category.assoc, Category.assoc, hcut.2]
  refine ⟨D,inferInstance,inferInstance,hfin,hPD,hQD,?_⟩
  intro Z u
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap C D))) := by
    rw [hstr]
    infer_instance
  constructor
  · intro hu
    obtain ⟨l,hl,_⟩ := (twoEqualityIdeal_existsUnique_lift_iff f P P' Q Q' hP hQ u).mp hu
    have hfac : (l ≫ Y.isoSpec.hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap C D)) = u := by
      rw [hstr]
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using! hl
    refine ⟨l ≫ Y.isoSpec.hom,hfac,?_⟩
    intro l' hl'
    exact (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap C D)))).mp
      (hl'.trans hfac.symm)
  · rintro ⟨l,hl,_⟩
    constructor
    · have hh := congrArg (fun k => l ≫ k) hPD
      simpa only [← Category.assoc,hl] using! hh
    · have hh := congrArg (fun k => l ≫ k) hQD
      simpa only [← Category.assoc,hl] using! hh

end VasiuICM.SectionEqualityCut
#print axioms VasiuICM.SectionEqualityCut.exists_finiteAlgebra_twoSectionEquality
