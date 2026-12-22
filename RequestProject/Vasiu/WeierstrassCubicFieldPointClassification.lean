import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! # Field points of the original projective Weierstrass scheme

The genuine Y/Z cover classifies sections over a field. In the Y chart,
vanishing of V forces U = 0 by the cubic equation. Otherwise the section
factors through the actual affine chart. Thus the previously constructed
map from affine Weierstrass points is a bijection on the original carrier.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart

private def algHomOfSpecSection {K R : Type u} [CommRing K] [CommRing R]
    [Algebra K R] (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _) : R →ₐ[K] K where
  __ := (Spec.preimage g).hom
  commutes' a := by
    have h := congrArg Spec.preimage hg
    simp only [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
    exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f.hom a) h

private theorem algHomOfSpecSection_spec {K R : Type u} [CommRing K] [CommRing R]
    [Algebra K R] (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 _) :
    Spec.map (CommRingCat.ofHom (algHomOfSpecSection g hg).toRingHom) = g :=
  Spec.map_preimage g

section AffineFactor
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- An actual affine-chart factorization of a section comes from an algebra map. -/
theorem exists_affineAlgSection_of_factor
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) (structureMorphism W))
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)))
    (hg : g ≫ affineChartInclusion W = s.1) :
    ∃ f : AffineCoordinateRing W →ₐ[A] A, affineAlgSection W f = s.1 := by
  have hover : g ≫ Spec.map (CommRingCat.ofHom
      (algebraMap A (AffineCoordinateRing W))) = 𝟙 _ := by
    rw [← affineChartInclusion_over W, ← Category.assoc, hg]
    exact s.2
  refine ⟨algHomOfSpecSection g hover, ?_⟩
  rw [affineAlgSection, algHomOfSpecSection_spec, hg]

end AffineFactor

section Field
variable {K : Type u} [Field K] (W : WeierstrassCurve K)

/-- A field-valued morphism globally factors through one member of the actual Y/Z cover. -/
theorem fieldMorphism_factors_inputChart
    (s : Spec (CommRingCat.of K) ⟶ projectiveScheme W) :
    (∃ g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (YAffineRing W)),
      g ≫ inputYChartInclusion W = s) ∨
    (∃ g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)),
      g ≫ affineChartInclusion W = s) := by
  let p : Spec (CommRingCat.of K) := default
  have hp : s p ∈ (inputYChartInclusion W).opensRange ⊔
      (affineChartInclusion W).opensRange := by
    rw [inputChartInclusions_sup_eq_top]
    trivial
  rcases hp with hy | hz
  · have hrange : Set.range s ⊆ Set.range (inputYChartInclusion W) := by
      rintro _ ⟨q, rfl⟩
      apply Scheme.Hom.mem_opensRange.mp
      simpa only [Subsingleton.elim q p] using! hy
    exact Or.inl ⟨IsOpenImmersion.lift (inputYChartInclusion W) s hrange,
      IsOpenImmersion.lift_fac _ _ _⟩
  · have hrange : Set.range s ⊆ Set.range (affineChartInclusion W) := by
      rintro _ ⟨q, rfl⟩
      apply Scheme.Hom.mem_opensRange.mp
      simpa only [Subsingleton.elim q p] using! hz
    exact Or.inr ⟨IsOpenImmersion.lift (affineChartInclusion W) s hrange,
      IsOpenImmersion.lift_fac _ _ _⟩

/-- The only Y-chart field point with V = 0 is the literal origin evaluation. -/
theorem yFieldAlgHom_eq_origin (f : YAffineRing W →ₐ[K] K)
    (hv : f (affineV W) = 0) : f.toRingHom = yOriginRingHom W := by
  have hb : f.toRingHom.comp ((algebraMap K (YAffineRing W) : K →+* YAffineRing W)) = RingHom.id K := by
    ext a
    exact f.commutes a
  have he : W.toProjective.Equation ![f (affineU W), 1, f (affineV W)] := by
    simpa only [hb, WeierstrassCurve.map_id] using!
      yCoordinateRing_equation_map W f.toRingHom
  rw [WeierstrassCurve.Projective.equation_iff] at he
  have hu3 : f (affineU W) ^ 3 = 0 := by
    simpa [WeierstrassCurve.Projective.fin3_def_ext, hv] using! he
  have hu : f (affineU W) = 0 := eq_zero_of_pow_eq_zero hu3
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change f ((algebraMap K (YAffineRing W) : K →+* YAffineRing W) a) =
        yOriginRingHom W ((algebraMap K (YAffineRing W) : K →+* YAffineRing W) a)
      rw [f.commutes, yOriginRingHom_base, Algebra.algebraMap_self, RingHom.id_apply]
    · exact hu.trans (yOriginRingHom_U W).symm
  · exact hv.trans (yOriginRingHom_V W).symm

/-- A section of the original projective scheme is its actual origin or an affine section. -/
theorem fieldSection_eq_origin_or_affine
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (structureMorphism W)) :
    s.1 = yOriginSection W ∨
      ∃ f : AffineCoordinateRing W →ₐ[K] K, affineAlgSection W f = s.1 := by
  rcases fieldMorphism_factors_inputChart W s.1 with ⟨g, hg⟩ | ⟨g, hg⟩
  · have hover : g ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap K (YAffineRing W) : K →+* YAffineRing W))) = 𝟙 _ := by
      rw [← inputYChartInclusion_over W, ← Category.assoc, hg]
      exact s.2
    let f := algHomOfSpecSection g hover
    have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = g :=
      algHomOfSpecSection_spec g hover
    by_cases hv : f (affineV W) = 0
    · left
      rw [← hg, ← hf, yFieldAlgHom_eq_origin W f hv]
      rfl
    · right
      have hpre : s.1 ⁻¹ᵁ (affineChartInclusion W).opensRange =
          PrimeSpectrum.basicOpen (f (affineV W)) := by
        rw [← hg, ← hf, Scheme.Hom.comp_preimage,
          affineChartInclusion_opensRange, inputYChartInclusion_preimage_z,
          SpecMap_preimage_basicOpen]
        rfl
      have hrange : Set.range s.1 ⊆ Set.range (affineChartInclusion W) := by
        rintro _ ⟨q, rfl⟩
        apply Scheme.Hom.mem_opensRange.mp
        change q ∈ s.1 ⁻¹ᵁ (affineChartInclusion W).opensRange
        rw [hpre]
        exact q.asIdeal.notMem_of_isUnit (isUnit_iff_ne_zero.mpr hv)
      exact exists_affineAlgSection_of_factor W s
        (IsOpenImmersion.lift (affineChartInclusion W) s.1 hrange)
        (IsOpenImmersion.lift_fac _ _ _)
  · exact Or.inr (exists_affineAlgSection_of_factor W s g hg)

/-- Every field-valued section of the actual elliptic projective cubic comes from a point. -/
theorem affinePointToSection_surjective [W.IsElliptic] :
    Function.Surjective (affinePointToSection W) := by
  intro s
  rcases fieldSection_eq_origin_or_affine W s with h | ⟨f, hf⟩
  · exact ⟨0, Subtype.ext h.symm⟩
  · have hn := W.toAffine.equation_iff_nonsingular.mp
      (affineCoordinateAlgHom_equation W f)
    refine ⟨.some _ _ hn, Subtype.ext ?_⟩
    change affineAlgSection W (affineEquationAlgHom W hn.1) = s.1
    rw [show affineEquationAlgHom W hn.1 = f from affineEquationAlgHom_coordinates W f]
    exact hf

/-- Carrier equivalence with the original projective scheme, proved from its genuine open cover. -/
def affinePointSectionEquiv [W.IsElliptic] : W.toAffine.Point ≃
    SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (structureMorphism W) :=
  Equiv.ofBijective (affinePointToSection W)
    ⟨affinePointToSection_injective W, affinePointToSection_surjective W⟩

@[simp] theorem affinePointSectionEquiv_apply [W.IsElliptic] (P : W.toAffine.Point) :
    affinePointSectionEquiv W P = affinePointToSection W P := rfl

end Field
end VasiuICM.WeierstrassCubic
