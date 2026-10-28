import RequestProject.Vasiu.ProjBasicOpenNaturality

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace AlgebraicGeometry.Proj
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Restriction of the actual native glued morphism to one source basic open. -/
@[reassoc] theorem basicOpen_ι_fromOfGlobalSections
    {X : Scheme.{u}} (f : A →+* Γ(X,⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    {t : A} {d : ℕ} (hd : 0 < d) (ht : t ∈ 𝒜 d) :
    (X.basicOpen (f t)).ι ≫ fromOfGlobalSections 𝒜 f hf =
      toBasicOpenOfGlobalSections 𝒜 f rfl hd ht ≫ (basicOpen 𝒜 t).ι := by
  rw [← Scheme.Hom.resLE_comp_ι (fromOfGlobalSections 𝒜 f hf)
      (fromOfGlobalSections_preimage_basicOpen 𝒜 f hf hd ht).ge,
    fromOfGlobalSections_resLE 𝒜 f hf hd ht]

/-- Naturality of the actual native Proj morphism under arbitrary source maps.
The proof uses morphism equality on the genuine source basic-open cover. -/
theorem fromOfGlobalSections_naturality
    {X Y : Scheme.{u}} (h : Y ⟶ X) (f : A →+* Γ(X,⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hq : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (h.appTop.hom.comp f) = ⊤) :
    h ≫ fromOfGlobalSections 𝒜 f hf =
      fromOfGlobalSections 𝒜 (h.appTop.hom.comp f) hq := by
  let q := h.appTop.hom.comp f
  refine (openCoverOfMapIrrelevantEqTop 𝒜 q hq).hom_ext _ _ ?_
  rintro ⟨d,t,hd,ht⟩
  change (Y.basicOpen (q t)).ι ≫ (h ≫ fromOfGlobalSections 𝒜 f hf) =
    (Y.basicOpen (q t)).ι ≫ fromOfGlobalSections 𝒜 q hq
  have he : Y.basicOpen (q t) ≤ h ⁻¹ᵁ X.basicOpen (f t) := by
    simp [q,Scheme.Hom.preimage_basicOpen]
  rw [← Category.assoc,← Scheme.Hom.resLE_comp_ι h he,Category.assoc,
    basicOpen_ι_fromOfGlobalSections 𝒜 f hf hd ht,
    basicOpen_ι_fromOfGlobalSections 𝒜 q hq hd ht]
  rw [← Category.assoc]
  exact congrArg (fun k => k ≫ (basicOpen 𝒜 t).ι)
    (toBasicOpenOfGlobalSections_naturality 𝒜 h f hd ht)

/-- The irrelevant-image condition after source pullback is automatic. -/
theorem map_irrelevant_comp_appTop_eq_top
    {X Y : Scheme.{u}} (h : Y ⟶ X) (f : A →+* Γ(X,⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (h.appTop.hom.comp f) = ⊤ := by
  rw [← Ideal.map_map,hf,Ideal.map_top]

end AlgebraicGeometry.Proj
#print axioms AlgebraicGeometry.Proj.fromOfGlobalSections_naturality
