import RequestProject.Vasiu.WeierstrassCubicOriginComplement

/-! # Restricting an arbitrary origin-preserving isomorphism to the affine chart

The affine chart of the original projective Weierstrass cubic is exactly
the complement of the original origin section. Consequently an arbitrary
scheme isomorphism preserving that section restricts to a unique isomorphism
of the actual affine charts. No chart-preservation assumption is supplied.

This is a prerequisite for recovering admissible coordinate changes on
overlaps. It does not prove that the resulting affine ring map is an
admissible Weierstrass variable change, or produce local equations for an
arbitrary elliptic family.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

/-- The actual affine open is exactly the complement of the original origin. -/
theorem mem_affineChart_iff_not_mem_origin_range (x : projectiveScheme W) :
    x ∈ (affineChartInclusion W).opensRange ↔
      x ∉ Set.range (yOriginSection W) := by
  constructor
  · rintro hx ⟨a, rfl⟩
    have ha : a ∈ yOriginSection W ⁻¹ᵁ (affineChartInclusion W).opensRange := hx
    rw [yOriginSection_preimage_affine_eq_bot] at ha
    exact ha
  · intro hx
    by_contra h
    exact hx (mem_origin_range_of_not_mem_affine W x h)

/-- Preserving the actual origin forces preservation of the actual affine open. -/
theorem originPreservingIso_mem_affine
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    {x : projectiveScheme W}
    (hx : x ∈ (affineChartInclusion W).opensRange) :
    e.hom x ∈ (affineChartInclusion W').opensRange := by
  apply (mem_affineChart_iff_not_mem_origin_range W' (e.hom x)).mpr
  rintro ⟨a, ha⟩
  have hax : yOriginSection W a = x := by
    apply (Scheme.homeoOfIso e).injective
    change e.hom (yOriginSection W a) = e.hom x
    have he : e.hom (yOriginSection W a) = yOriginSection W' a := by
      simpa only [Scheme.Hom.comp_apply] using!
        congrArg (fun f : Spec (CommRingCat.of A) ⟶ projectiveScheme W' => f a) hO
    exact he.trans ha
  exact (mem_affineChart_iff_not_mem_origin_range W x).mp hx ⟨a, hax⟩

/-- The range inclusion needed for open-immersion lifting is a theorem. -/
theorem originPreservingIso_affine_range_subset
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    Set.range (affineChartInclusion W ≫ e.hom) ⊆
      Set.range (affineChartInclusion W') := by
  rintro _ ⟨x, rfl⟩
  apply Scheme.Hom.mem_opensRange.mp
  exact originPreservingIso_mem_affine W W' e hO
    (Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩)

/-- Restriction of the arbitrary original isomorphism to the actual affine chart. -/
def affineChartMapOfOriginPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶
      Spec (CommRingCat.of (AffineCoordinateRing W')) :=
  IsOpenImmersion.lift (affineChartInclusion W')
    (affineChartInclusion W ≫ e.hom)
    (originPreservingIso_affine_range_subset W W' e hO)

@[reassoc] theorem affineChartMapOfOriginPreservingIso_inclusion
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    affineChartMapOfOriginPreservingIso W W' e hO ≫ affineChartInclusion W' =
      affineChartInclusion W ≫ e.hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- The inverse original isomorphism preserves the same origin section. -/
theorem originPreservingIso_inv
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    yOriginSection W' ≫ e.inv = yOriginSection W := by
  rw [← hO, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The two open-immersion lifts are genuine inverse scheme morphisms. -/
def affineChartIsoOfOriginPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    Spec (CommRingCat.of (AffineCoordinateRing W)) ≅
      Spec (CommRingCat.of (AffineCoordinateRing W')) where
  hom := affineChartMapOfOriginPreservingIso W W' e hO
  inv := affineChartMapOfOriginPreservingIso W' W e.symm
    (originPreservingIso_inv W W' e hO)
  hom_inv_id := by
    apply (cancel_mono (affineChartInclusion W)).mp
    rw [Category.assoc, affineChartMapOfOriginPreservingIso_inclusion,
      ← Category.assoc, affineChartMapOfOriginPreservingIso_inclusion,
      Category.assoc, Iso.symm_hom, e.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (affineChartInclusion W')).mp
    rw [Category.assoc, affineChartMapOfOriginPreservingIso_inclusion,
      ← Category.assoc, affineChartMapOfOriginPreservingIso_inclusion,
      Category.assoc, Iso.symm_hom, e.inv_hom_id, Category.comp_id, Category.id_comp]

@[reassoc] theorem affineChartIsoOfOriginPreservingIso_inclusion
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    (affineChartIsoOfOriginPreservingIso W W' e hO).hom ≫ affineChartInclusion W' =
      affineChartInclusion W ≫ e.hom :=
  affineChartMapOfOriginPreservingIso_inclusion W W' e hO

/-- An arbitrary origin-preserving original isomorphism has a unique affine restriction. -/
theorem existsUnique_affineChartIso_of_originPreserving
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃! eAff : Spec (CommRingCat.of (AffineCoordinateRing W)) ≅
        Spec (CommRingCat.of (AffineCoordinateRing W')),
      eAff.hom ≫ affineChartInclusion W' = affineChartInclusion W ≫ e.hom := by
  refine ⟨affineChartIsoOfOriginPreservingIso W W' e hO,
    affineChartIsoOfOriginPreservingIso_inclusion W W' e hO, ?_⟩
  intro eAff hAff
  apply Iso.ext
  apply (cancel_mono (affineChartInclusion W')).mp
  exact hAff.trans (affineChartIsoOfOriginPreservingIso_inclusion W W' e hO).symm

-- Mathlib v4.34: the rewrites here run away under the project-wide `respectTransparency := false`.
set_option backward.isDefEq.respectTransparency true in
/-- An isomorphism over the original coefficient base restricts over that same base. -/
@[reassoc] theorem affineChartIsoOfOriginPreservingIso_over
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) :
    (affineChartIsoOfOriginPreservingIso W W' e hO).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W'))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))) := by
  rw [← affineChartInclusion_over W', ← Category.assoc,
    affineChartIsoOfOriginPreservingIso_inclusion, Category.assoc, he,
    affineChartInclusion_over]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.existsUnique_affineChartIso_of_originPreserving
#print axioms VasiuICM.WeierstrassCubic.affineChartIsoOfOriginPreservingIso_over
