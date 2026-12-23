import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # A section disjoint from the original origin has affine coordinates

The actual Y/Z cover proves that every point outside the affine chart lies
in the original origin section. Prime quotients are used for this topological
statement only. The resulting open-immersion factorization is an equality of
scheme morphisms over the arbitrary original coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem yMap_U_zero_of_V_zero {B : Type u} [CommRing B] [IsDomain B]
    (f : YAffineRing W →+* B) (hv : f (affineV W) = 0) : f (affineU W) = 0 := by
  have h := (WeierstrassCurve.Projective.equation_iff _).mp
    (yCoordinateRing_equation_map W f)
  have hu : f (affineU W) ^ 3 = 0 := by
    simpa only [WeierstrassCurve.Projective.fin3_def_ext, hv, one_pow, one_mul, mul_one,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, neg_eq_zero] using h
  exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hu

/-- A prime of the Y chart at V=0 comes from the actual origin augmentation. -/
theorem yPrime_in_origin_of_V_mem (x : PrimeSpectrum (YAffineRing W))
    (hv : affineV W ∈ x.asIdeal) :
    ∃ a : PrimeSpectrum A, PrimeSpectrum.comap (yOriginRingHom W) a = x := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let B := YAffineRing W ⧸ x.asIdeal
  let q : YAffineRing W →+* B := Ideal.Quotient.mk x.asIdeal
  have hv' : q (affineV W) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  have hu' : q (affineU W) = 0 := yMap_U_zero_of_V_zero W q hv'
  let b : A →+* B := q.comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))
  have hq : b.comp (yOriginRingHom W) = q := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change b (yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
        rw [yOriginRingHom_base]
        rfl
      · change b (yOriginRingHom W (affineU W)) = q (affineU W)
        rw [yOriginRingHom_U, map_zero, hu']
    · change b (yOriginRingHom W (affineV W)) = q (affineV W)
      rw [yOriginRingHom_V, map_zero, hv']
  let z : PrimeSpectrum B := ⟨⊥, inferInstance⟩
  refine ⟨PrimeSpectrum.comap b z, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hq]
  apply PrimeSpectrum.ext
  ext r
  change q r ∈ (⊥ : Ideal B) ↔ r ∈ x.asIdeal
  rw [Ideal.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Every point outside the actual affine chart lies in the original origin. -/
theorem mem_origin_range_of_not_mem_affine (x : projectiveScheme W)
    (hx : x ∉ (affineChartInclusion W).opensRange) :
    x ∈ Set.range (yOriginSection W) := by
  have hcover : x ∈ (inputYChartInclusion W).opensRange ⊔
      (affineChartInclusion W).opensRange := by
    rw [inputChartInclusions_sup_eq_top]
    trivial
  rcases hcover with hy | hz
  · obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hy
    have hn : y ∉ inputYChartInclusion W ⁻¹ᵁ (affineChartInclusion W).opensRange := by
      change inputYChartInclusion W y ∉ (affineChartInclusion W).opensRange
      rwa [hy]
    rw [affineChartInclusion_opensRange, inputYChartInclusion_preimage_z] at hn
    have hv : affineV W ∈ y.asIdeal := by
      change ¬ affineV W ∉ y.asIdeal at hn
      exact not_not.mp hn
    obtain ⟨a, ha⟩ := yPrime_in_origin_of_V_mem W y hv
    refine ⟨a, ?_⟩
    change inputYChartInclusion W (PrimeSpectrum.comap (yOriginRingHom W) a) = x
    rw [ha, hy]
  · exact (hx hz).elim

/-- Disjointness from the original origin supplies actual global affine
coordinates and exact equality with the original scheme section. -/
theorem exists_affineAlgSection_of_disjoint_origin
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) (structureMorphism W))
    (hdis : Disjoint (Set.range s.1) (Set.range (yOriginSection W))) :
    ∃ f : AffineCoordinateRing W →ₐ[A] A, affineAlgSection W f = s.1 := by
  have hr : Set.range s.1 ⊆ Set.range (affineChartInclusion W) := by
    rintro _ ⟨x, rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    by_contra hx
    have ho := mem_origin_range_of_not_mem_affine W (s.1 x) hx
    exact Set.disjoint_iff_forall_ne.mp hdis ⟨x, rfl⟩ ho rfl
  exact exists_affineAlgSection_of_factor W s
    (IsOpenImmersion.lift (affineChartInclusion W) s.1 hr)
    (IsOpenImmersion.lift_fac _ _ _)

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.exists_affineAlgSection_of_disjoint_origin
