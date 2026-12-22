import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart

/-! # The two genuine input charts cover the projective Weierstrass cubic

For the actual homogeneous coordinate quotient, the three coordinates generate
the ring over its degree-zero part. They therefore cover its projective spectrum.
The cubic equation shows that a prime containing Y and Z also contains X, so
the two standard opens D(Y) and D(Z) already cover the entire original scheme.

All results hold over an arbitrary commutative base ring and for every
Weierstrass equation. There is no ellipticity, reducedness, or field hypothesis.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open MvPolynomial AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual quotient coordinates generate over the actual degree-zero ring. -/
theorem coord_adjoin_degreeZero_eq_top :
    Algebra.adjoin (degree W 0) (Set.range (coord W)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotientMap W p ∈ Algebra.adjoin (degree W 0) (Set.range (coord W))
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact (Algebra.adjoin (degree W 0) (Set.range (coord W))).algebraMap_mem
        (degreeZeroEquiv W a)
  | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The three coordinate basic opens cover the genuine projective quotient. -/
theorem iSup_coord_basicOpen_eq_top :
    (⨆ i : Fin 3, Proj.basicOpen (degree W) (coord W i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (degree W) (coord W)
    (fun i => ⟨1, coord_mem_degree W i⟩) (coord_adjoin_degreeZero_eq_top W)

/-- The defining homogeneous cubic, expressed in its own quotient coordinates. -/
theorem coordinateRing_cubic_relation :
    coord W 1 ^ 2 * coord W 2 +
        quotientMap W (C W.a₁) * coord W 0 * coord W 1 * coord W 2 +
        quotientMap W (C W.a₃) * coord W 1 * coord W 2 ^ 2 -
      (coord W 0 ^ 3 + quotientMap W (C W.a₂) * coord W 0 ^ 2 * coord W 2 +
        quotientMap W (C W.a₄) * coord W 0 * coord W 2 ^ 2 +
        quotientMap W (C W.a₆) * coord W 2 ^ 3) = 0 := by
  have h : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [WeierstrassCurve.Projective.polynomial, map_sub, map_add,
    map_mul, map_pow, coord] using h

/-- In any prime of the actual coordinate quotient, vanishing of Y and Z
forces vanishing of X. This uses primality, not reducedness of the base. -/
theorem coord_zero_mem_of_y_z_mem (I : Ideal (CoordinateRing W)) [I.IsPrime]
    (hy : y W ∈ I) (hz : z W ∈ I) : coord W 0 ∈ I := by
  have hy' : Ideal.Quotient.mk I (coord W 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hz' : Ideal.Quotient.mk I (coord W 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have h := congrArg (Ideal.Quotient.mk I) (coordinateRing_cubic_relation W)
  have hx : Ideal.Quotient.mk I (coord W 0) ^ 3 = 0 := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_zero, hy', hz',
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_eq_zero] using h
  apply (inferInstance : I.IsPrime).mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_pow] using! hx

/-- The standard Y and Z charts cover the whole original projective cubic. -/
theorem y_z_basicOpen_sup_eq_top :
    Proj.basicOpen (degree W) (y W) ⊔ Proj.basicOpen (degree W) (z W) = ⊤ := by
  classical
  apply top_le_iff.mp
  intro p hp
  change p ∈ Proj.basicOpen (degree W) (y W) ∨
    p ∈ Proj.basicOpen (degree W) (z W)
  by_contra h
  have hyz := not_or.mp h
  have hy : y W ∈ p.asHomogeneousIdeal := not_not.mp hyz.1
  have hz : z W ∈ p.asHomogeneousIdeal := not_not.mp hyz.2
  have hx : coord W 0 ∈ p.asHomogeneousIdeal :=
    coord_zero_mem_of_y_z_mem W p.asHomogeneousIdeal.toIdeal hy hz
  have hp' : p ∈ ⨆ i : Fin 3, Proj.basicOpen (degree W) (coord W i) := by
    rw [iSup_coord_basicOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp'
  fin_cases i
  · exact hi hx
  · exact hi hy
  · exact hi hz

/-- `true` is the standard Y-chart and `false` is the standard Z-chart. -/
def inputChartOpen : Bool → (projectiveScheme W).Opens
  | true => Proj.basicOpen (degree W) (y W)
  | false => Proj.basicOpen (degree W) (z W)

theorem inputChartOpen_iSup_eq_top : (⨆ i, inputChartOpen W i) = ⊤ := by
  rw [iSup_bool_eq]
  exact y_z_basicOpen_sup_eq_top W

/-- A two-member scheme open cover by the genuine D(Y) and D(Z) restrictions. -/
def inputProjectiveOpenCover : (projectiveScheme W).OpenCover :=
  Scheme.openCoverOfIsOpenCover (projectiveScheme W) (inputChartOpen W)
    (.mk (inputChartOpen_iSup_eq_top W))

@[simp] theorem inputProjectiveOpenCover_true :
    (inputProjectiveOpenCover W).f true =
      (Proj.basicOpen (degree W) (y W)).ι := rfl

@[simp] theorem inputProjectiveOpenCover_false :
    (inputProjectiveOpenCover W).f false =
      (Proj.basicOpen (degree W) (z W)).ι := rfl

/-- The existing Y-coordinate-ring inclusion has precisely the standard Y open. -/
@[simp] theorem inputYChartInclusion_opensRange :
    (inputYChartInclusion W).opensRange = Proj.basicOpen (degree W) (y W) := by
  unfold inputYChartInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- The existing affine Weierstrass inclusion has precisely the standard Z open. -/
@[simp] theorem affineChartInclusion_opensRange :
    (affineChartInclusion W).opensRange = Proj.basicOpen (degree W) (z W) := by
  haveI : IsIso (Spec.map (CommRingCat.ofHom (chartToAffine W))) := by
    change IsIso (Scheme.Spec.mapIso (zChartRingEquiv W).toCommRingCatIso.op).hom
    infer_instance
  unfold affineChartInclusion zChartInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Opens.opensRange_ι]

/-- The two pre-existing affine input inclusions jointly cover the projective cubic. -/
theorem inputChartInclusions_sup_eq_top :
    (inputYChartInclusion W).opensRange ⊔ (affineChartInclusion W).opensRange = ⊤ := by
  rw [inputYChartInclusion_opensRange, affineChartInclusion_opensRange]
  exact y_z_basicOpen_sup_eq_top W

end VasiuICM.WeierstrassCubic
