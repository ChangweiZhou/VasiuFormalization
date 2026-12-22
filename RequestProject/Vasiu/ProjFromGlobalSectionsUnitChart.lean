import RequestProject.Vasiu.HomogeneousAwayProjectiveMap
import RequestProject.Vasiu.ProjBasicOpenNaturality

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM

/-- When the image of the homogeneous denominator is already invertible,
the native single-chart Proj map is the restriction of the literal Away.lift
map from the whole source. This is an equality of scheme morphisms. -/
theorem proj_toBasicOpenOfGlobalSections_of_isUnit
    {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (X : Scheme.{u})
    (f : A →+* Γ(X,⊤)) (t : A) {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d)
    (hu : IsUnit (f t)) :
    Proj.toBasicOpenOfGlobalSections 𝒜 f rfl hd ht =
      (X.basicOpen (f t)).ι ≫ X.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          ((IsLocalization.Away.lift (S := Localization.Away t) (g := f) t hu).comp
            (algebraMap (Away 𝒜 t) (Localization.Away t)))) ≫
        (Proj.basicOpenIsoSpec 𝒜 t ht hd).inv := by
  let hf : Submonoid.powers t ≤ (Submonoid.powers (f t)).comap f := by
    rw [← Submonoid.map_le_iff_le_comap,Submonoid.map_powers]
  let l : Localization.Away t →+* Localization.Away (f t) :=
    IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers (f t)) _ f hf
  let e : Localization.Away t →+* Γ(X,⊤) :=
    IsLocalization.Away.lift (S := Localization.Away t) (g := f) t hu
  have hc : l = (algebraMap Γ(X,⊤) (Localization.Away (f t))).comp e := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    ext a
    simp only [RingHom.comp_apply,l,e,IsLocalization.map_eq,IsLocalization.Away.lift_eq]
  change globalSectionsBasicOpenToLocalizationSpec X (f t) ≫
    Spec.map (CommRingCat.ofHom (l.comp (algebraMap (Away 𝒜 t) (Localization.Away t)))) ≫
      (Proj.basicOpenIsoSpec 𝒜 t ht hd).inv = _
  rw [hc]
  simp only [RingHom.comp_assoc,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  rw [globalSectionsBasicOpenToLocalizationSpec_fac_assoc]

/-- The actual global native Proj construction equals its explicit
single-chart factorization whenever that chart denominator is a unit. -/
theorem proj_fromOfGlobalSections_of_isUnit
    {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (X : Scheme.{u})
    (f : A →+* Γ(X,⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (t : A) {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d) (hu : IsUnit (f t)) :
    Proj.fromOfGlobalSections 𝒜 f hf =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.lift (S := Localization.Away t) (g := f) t hu).comp
          (algebraMap (Away 𝒜 t) (Localization.Away t)))) ≫
        (Proj.basicOpenIsoSpec 𝒜 t ht hd).inv ≫ (Proj.basicOpen 𝒜 t).ι := by
  have htop : X.basicOpen (f t) = ⊤ := X.basicOpen_of_isUnit hu
  letI : IsIso (X.basicOpen (f t)).ι := by
    rw [htop,← Scheme.topIso_hom]
    infer_instance
  apply (cancel_epi (X.basicOpen (f t)).ι).mp
  rw [← Scheme.Hom.resLE_comp_ι (Proj.fromOfGlobalSections 𝒜 f hf)
    (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hd ht).ge,
    Proj.fromOfGlobalSections_resLE 𝒜 f hf hd ht,
    proj_toBasicOpenOfGlobalSections_of_isUnit 𝒜 X f t hd ht hu]
  simp only [Category.assoc]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The requested bridge for actual three coordinate functions: the native
fromOfGlobalSections map equals our actual degree-zero chart factorization. -/
theorem fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (ha : IsUnit (a j))
    (hf : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ a) = ⊤) :
    Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.eval₂Hom ρ a) hf = homogeneousCoordinatesToProjViaChart X ρ a j ha := by
  simpa only [homogeneousCoordinatesToProjViaChart,homogeneousCoordinatesToBasicOpen,
    homogeneousCoordinateAwayEvaluation,Category.assoc] using
    proj_fromOfGlobalSections_of_isUnit
    (MvPolynomial.homogeneousSubmodule (Fin 3) R) X (MvPolynomial.eval₂Hom ρ a) hf
    (MvPolynomial.X j) (show 0 < (1 : ℕ) by decide) (MvPolynomial.isHomogeneous_X R j)
    (by simpa only [MvPolynomial.eval₂Hom_X'] using! ha)

end VasiuICM
#print axioms VasiuICM.fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart
