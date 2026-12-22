import RequestProject.Vasiu.WeierstrassCubicInputInfinityOverlapAgreement
import RequestProject.Vasiu.WeierstrassCubicInputYZTransition

/-! # The two overlap maps have the same actual projective inputs

This identifies the newly constructed ring maps inside the original relative
projective square, using the original homogeneous Y/Z localization transition.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def inputInfinityOverlapHomogeneous : CoordinateRing W →+* InputInfinityOverlapRing W :=
  (inputInfinityOverlapLeft W).comp (dehomYCubic W)

theorem inputInfinityOverlapHomogeneous_coord (i : Fin 3) :
    inputInfinityOverlapHomogeneous W (coord W i) =
      ![inputInfinityOverlapU W, 1, inputInfinityOverlapV W] i := by
  fin_cases i <;>
    simp [inputInfinityOverlapHomogeneous, coord, dehomYCubic_quotientMap,
      yDehomogenize, inputInfinityOverlapU, inputInfinityOverlapV, affineU, affineV]

theorem inputInfinityOverlapHomogeneous_base (a : A) :
    inputInfinityOverlapHomogeneous W (quotientMap W (MvPolynomial.C a)) =
      inputInfinityOverlapBase W a := by
  change inputInfinityOverlapLeft W
    (dehomYCubic W (quotientMap W (MvPolynomial.C a))) = _
  rw [dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  change inputInfinityOverlapLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = _
  exact inputInfinityOverlapLeft_base W a

/-- Normalizing the first input by v agrees as a morphism into the original
projective cubic, including over nonreduced coefficient rings. -/
theorem inputInfinityOverlap_first_projective :
    Spec.map (CommRingCat.ofHom (inputInfinityOverlapLeft W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (inputInfinityOverlapFirst W)) ≫ affineChartInclusion W := by
  change Spec.map (CommRingCat.ofHom (inputInfinityOverlapLeft W)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine inputYz_compare W (inputInfinityOverlapHomogeneous W) 1
    (inputInfinityOverlapInvV W) ?_ ?_
    (inputInfinityOverlapLeft W) (inputInfinityOverlapFirst W) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [y, inputInfinityOverlapHomogeneous_coord,
      WeierstrassCurve.Projective.fin3_def_ext, one_mul]
  · change inputInfinityOverlapHomogeneous W (coord W 2) * inputInfinityOverlapInvV W = 1
    rw [inputInfinityOverlapHomogeneous_coord]
    exact inputInfinityOverlapInvV_spec W
  · intro a
    rw [inputInfinityOverlapLeft_base, inputInfinityOverlapHomogeneous_base]
  · rw [inputInfinityOverlapHomogeneous_coord]
    change inputInfinityOverlapU W = inputInfinityOverlapU W * 1
    rw [mul_one]
  · rw [inputInfinityOverlapHomogeneous_coord]
    change inputInfinityOverlapV W = inputInfinityOverlapV W * 1
    rw [mul_one]
  · intro a
    rw [inputInfinityOverlapFirst_base, inputInfinityOverlapHomogeneous_base]
  · rw [inputInfinityOverlapFirst_X, inputInfinityOverlapHomogeneous_coord]
    rfl
  · rw [inputInfinityOverlapFirst_Y, inputInfinityOverlapHomogeneous_coord]
    change inputInfinityOverlapInvV W = 1 * inputInfinityOverlapInvV W
    rw [one_mul]

private theorem inputInfinityOverlapNew_left :
    (inputInfinityOverlapFromNew W).comp
      ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
        (inputInfinityPairLeft W)) = inputInfinityOverlapLeft W := by
  apply RingHom.ext
  intro r
  exact inputInfinityOverlapFromNew_pair W (inputInfinityPairLeft W r)

private theorem inputInfinityOverlapNew_right :
    (inputInfinityOverlapFromNew W).comp
      ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
        (inputInfinityPairRight W)) = inputInfinityOverlapRight W := by
  apply RingHom.ext
  intro r
  exact inputInfinityOverlapFromNew_pair W (inputInfinityPairRight W r)

private theorem inputInfinityOverlapSecant_left :
    (inputInfinityOverlapFromSecant W).comp (secantLeft W) = inputInfinityOverlapFirst W :=
  RingHom.ext (inputInfinityOverlapFromSecant_left W)

private theorem inputInfinityOverlapSecant_right :
    (inputInfinityOverlapFromSecant W).comp (secantRight W) = inputInfinityOverlapRight W :=
  RingHom.ext (inputInfinityOverlapFromSecant_right W)

/-- Both actual overlap maps give the same pair of projective inputs. -/
theorem inputInfinityOverlap_square :
    inputInfinityOverlapToNew W ≫ inputInfinityOpenInclusion W =
      inputInfinityOverlapToSecant W ≫ secantOpenInclusion W := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc,
      inputInfinityOpenInclusion_fst, secantOpenInclusion_fst]
    simp only [inputInfinityOverlapToNew, inputInfinityOverlapToSecant,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
        ((inputInfinityOverlapFromNew W).comp
          ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
            (inputInfinityPairLeft W)))) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom
        ((inputInfinityOverlapFromSecant W).comp (secantLeft W))) ≫ affineChartInclusion W
    rw [inputInfinityOverlapNew_left, inputInfinityOverlapSecant_left]
    exact inputInfinityOverlap_first_projective W
  · rw [Category.assoc, Category.assoc,
      inputInfinityOpenInclusion_snd, secantOpenInclusion_snd]
    simp only [inputInfinityOverlapToNew, inputInfinityOverlapToSecant,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
        ((inputInfinityOverlapFromNew W).comp
          ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
            (inputInfinityPairRight W)))) ≫ affineChartInclusion W =
      Spec.map (CommRingCat.ofHom
        ((inputInfinityOverlapFromSecant W).comp (secantRight W))) ≫ affineChartInclusion W
    rw [inputInfinityOverlapNew_right, inputInfinityOverlapSecant_right]

/-- The D(vE) comparison really is over the previously embedded affine pair. -/
theorem inputInfinityOverlap_affinePair_inclusion :
    inputInfinityOverlapToNew W ≫ inputInfinityOpenInclusion W =
      inputInfinityOverlapToAffine W ≫ affinePairOpenInclusion W := by
  rw [inputInfinityOverlap_square]
  change inputInfinityOverlapToSecant W ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))) ≫
      affinePairOpenInclusion W) = _
  rw [← Category.assoc, inputInfinityOverlapToSecant_affine]

@[reassoc] theorem inputInfinityOverlap_inclusion_over :
    inputInfinityOverlapToNew W ≫ inputInfinityOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W =
        Spec.map (CommRingCat.ofHom (inputInfinityOverlapBase W)) := by
  rw [inputInfinityOpenInclusion_over]
  simp only [inputInfinityOverlapToNew, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact inputInfinityOverlapFromNew_base W

end VasiuICM.WeierstrassCubic
