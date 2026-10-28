import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- The precise source-to-localization factor appearing in native Proj maps. -/
def globalSectionsBasicOpenToLocalizationSpec (X : Scheme.{u}) (x : Γ(X,⊤)) :
    (X.basicOpen x).toScheme ⟶ Spec (.of (Localization.Away x)) :=
  (X.isoOfEq (X.toSpecΓ_preimage_basicOpen x)).inv ≫ X.toSpecΓ ∣_ _ ≫
    (basicOpenIsoSpecAway x).hom

@[reassoc] theorem globalSectionsBasicOpenToLocalizationSpec_fac
    (X : Scheme.{u}) (x : Γ(X,⊤)) :
    globalSectionsBasicOpenToLocalizationSpec X x ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X,⊤) (Localization.Away x))) =
    (X.basicOpen x).ι ≫ X.toSpecΓ := by
  simp only [globalSectionsBasicOpenToLocalizationSpec,basicOpenIsoSpecAway,
    Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac,
    morphismRestrict_ι,Scheme.isoOfEq_inv,Scheme.homOfLE_ι_assoc]

/-- Arbitrary source-morphism naturality of that precise factor. The proof
cancels the open immersion Spec(localization) → Spec(global ring). -/
theorem globalSectionsBasicOpenToLocalizationSpec_naturality
    {X Y : Scheme.{u}} (h : Y ⟶ X) (x : Γ(X,⊤)) :
    let hx : Submonoid.powers x ≤
        (Submonoid.powers (h.appTop x)).comap h.appTop.hom := by
      rw [← Submonoid.map_le_iff_le_comap,Submonoid.map_powers]
    h.resLE (X.basicOpen x) (Y.basicOpen (h.appTop x))
        (by simp [Scheme.Hom.preimage_basicOpen]) ≫
      globalSectionsBasicOpenToLocalizationSpec X x =
    globalSectionsBasicOpenToLocalizationSpec Y (h.appTop x) ≫
      Spec.map (CommRingCat.ofHom
        (IsLocalization.map (M := Submonoid.powers x)
          (T := Submonoid.powers (h.appTop x))
          (Localization.Away (h.appTop x)) h.appTop.hom hx :
          Localization.Away x →+* Localization.Away (h.appTop x))) := by
  dsimp only
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X,⊤) (Localization.Away x))))]
  simp only [Category.assoc,globalSectionsBasicOpenToLocalizationSpec_fac,
    Scheme.Hom.resLE_comp_ι_assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    IsLocalization.map_comp]
  rw [CommRingCat.ofHom_comp,Spec.map_comp]
  simp only [globalSectionsBasicOpenToLocalizationSpec_fac_assoc,
    Scheme.toSpecΓ_naturality,CommRingCat.ofHom_hom]

end VasiuICM

namespace AlgebraicGeometry.Proj
open HomogeneousLocalization
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Genuine scheme-map naturality of native Proj's single-basic-open map.
No open-immersion hypothesis on the source morphism is necessary. -/
theorem toBasicOpenOfGlobalSections_naturality
    {X Y : Scheme.{u}} (h : Y ⟶ X) (f : A →+* Γ(X,⊤))
    {t : A} {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d) :
    h.resLE (X.basicOpen (f t)) (Y.basicOpen (h.appTop (f t)))
        (by simp [Scheme.Hom.preimage_basicOpen]) ≫
      toBasicOpenOfGlobalSections 𝒜 f rfl hd ht =
    toBasicOpenOfGlobalSections 𝒜 (h.appTop.hom.comp f) rfl hd ht := by
  let hf : Submonoid.powers t ≤ (Submonoid.powers (f t)).comap f := by
    rw [← Submonoid.map_le_iff_le_comap,Submonoid.map_powers]
  let hh : Submonoid.powers (f t) ≤
      (Submonoid.powers (h.appTop (f t))).comap h.appTop.hom := by
    rw [← Submonoid.map_le_iff_le_comap,Submonoid.map_powers]
  let hq : Submonoid.powers t ≤
      (Submonoid.powers (h.appTop (f t))).comap (h.appTop.hom.comp f) :=
    fun _ hz => hh (hf hz)
  let lf : Localization.Away t →+* Localization.Away (f t) :=
    IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers (f t)) _ f hf
  let lh : Localization.Away (f t) →+* Localization.Away (h.appTop (f t)) :=
    IsLocalization.map (M := Submonoid.powers (f t))
      (T := Submonoid.powers (h.appTop (f t))) _ h.appTop.hom hh
  let lq : Localization.Away t →+* Localization.Away (h.appTop (f t)) :=
    IsLocalization.map (M := Submonoid.powers t)
      (T := Submonoid.powers (h.appTop (f t))) _ (h.appTop.hom.comp f) hq
  have hc : lh.comp lf = lq := by
    exact IsLocalization.map_comp_map hf hh
  change h.resLE _ _ _ ≫ (VasiuICM.globalSectionsBasicOpenToLocalizationSpec X (f t) ≫
      Spec.map (CommRingCat.ofHom (lf.comp (algebraMap _ (Localization.Away t)))) ≫
      (basicOpenIsoSpec 𝒜 t ht hd).inv) =
    VasiuICM.globalSectionsBasicOpenToLocalizationSpec Y (h.appTop (f t)) ≫
      Spec.map (CommRingCat.ofHom (lq.comp (algebraMap _ (Localization.Away t)))) ≫
      (basicOpenIsoSpec 𝒜 t ht hd).inv
  rw [← Category.assoc,← Category.assoc,
    VasiuICM.globalSectionsBasicOpenToLocalizationSpec_naturality]
  simp only [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    ← RingHom.comp_assoc]
  exact congrArg (fun k : Localization.Away t →+* Localization.Away (h.appTop (f t)) =>
    VasiuICM.globalSectionsBasicOpenToLocalizationSpec Y (h.appTop (f t)) ≫
      Spec.map (CommRingCat.ofHom (k.comp (algebraMap (Away 𝒜 t) (Localization.Away t)))) ≫
      (basicOpenIsoSpec 𝒜 t ht hd).inv) hc

end AlgebraicGeometry.Proj
#print axioms VasiuICM.globalSectionsBasicOpenToLocalizationSpec_naturality
#print axioms AlgebraicGeometry.Proj.toBasicOpenOfGlobalSections_naturality
