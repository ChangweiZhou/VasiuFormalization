import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicInputInfinityAttachment

/-! # The genuine intersection of the two invariant negation domains -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def negationYScheme : Scheme := Spec (CommRingCat.of (NegationYRing W))
def negationYInclusion : negationYScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (negationYMap W)) ≫ inputYChartInclusion W
instance negationYInclusion_isOpenImmersion : IsOpenImmersion (negationYInclusion W) := by
  dsimp only [negationYInclusion, negationYMap]
  infer_instance

@[reassoc] theorem negationYInclusion_over : negationYInclusion W ≫ structureMorphism W =
    Spec.map (CommRingCat.ofHom (negationYBase W)) := by
  simp only [negationYInclusion, Category.assoc, inputYChartInclusion_over, ← Spec.map_comp]
  rfl

def affineNegation : Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶
    Spec (CommRingCat.of (AffineCoordinateRing W)) :=
  Spec.map (CommRingCat.ofHom (affineNegationRingHom W))
def negationY : negationYScheme W ⟶ negationYScheme W :=
  Spec.map (CommRingCat.ofHom (negationYEnd W))

@[reassoc] theorem affineNegation_involutive : affineNegation W ≫ affineNegation W = 𝟙 _ := by
  simp only [affineNegation, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((affineNegationRingHom W).comp (affineNegationRingHom W))) = _
  rw [affineNegationRingHom_involutive]
  exact Spec.map_id _
@[reassoc] theorem negationY_involutive : negationY W ≫ negationY W = 𝟙 _ := by
  simp only [negationY, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((negationYEnd W).comp (negationYEnd W))) = _
  rw [negationYEnd_involutive]
  exact Spec.map_id _

@[reassoc] theorem affineNegation_over : affineNegation W ≫ affineChartInclusion W ≫ structureMorphism W =
    affineChartInclusion W ≫ structureMorphism W := by
  simp only [affineNegation, affineChartInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (affineNegationRingHom_base W)

@[reassoc] theorem negationY_over : negationY W ≫ negationYInclusion W ≫ structureMorphism W =
    negationYInclusion W ≫ structureMorphism W := by
  simp only [negationY, negationYInclusion_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change negationYEnd W (negationYMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
  rw [negationYEnd_map, negationYOutput_base]
  rfl

abbrev NegationOverlapRing := Localization.Away (negationYV W)
private instance negationOverlapRing_commRing : CommRing (NegationOverlapRing W) :=
  inferInstanceAs (CommRing (Localization.Away (negationYV W)))
def negationOverlapMap : NegationYRing W →+* NegationOverlapRing W := algebraMap _ _
def negationOverlapYMap : YAffineRing W →+* NegationOverlapRing W :=
  (negationOverlapMap W).comp (negationYMap W)
def negationOverlapBase : A →+* NegationOverlapRing W :=
  (negationOverlapMap W).comp (negationYBase W)
def negationOverlapU : NegationOverlapRing W := negationOverlapMap W (negationYU W)
def negationOverlapV : NegationOverlapRing W := negationOverlapMap W (negationYV W)
def negationOverlapN : NegationOverlapRing W := negationOverlapMap W (negationYN W)
def negationOverlapInvN : NegationOverlapRing W := negationOverlapMap W (negationYInv W)
def negationOverlapInvV : NegationOverlapRing W :=
  IsLocalization.Away.invSelf (S := NegationOverlapRing W) (negationYV W)

theorem negationOverlapInvV_spec : negationOverlapV W * negationOverlapInvV W = 1 :=
  IsLocalization.Away.mul_invSelf (S := NegationOverlapRing W) (negationYV W)
theorem negationOverlapInvN_spec : negationOverlapN W * negationOverlapInvN W = 1 := by
  simpa only [negationOverlapN, negationOverlapInvN, ← map_mul, map_one] using!
    congrArg (negationOverlapMap W) (negationYInv_spec W)

theorem negationOverlapN_formula : negationOverlapN W =
    -1 - negationOverlapBase W W.a₁ * negationOverlapU W -
      negationOverlapBase W W.a₃ * negationOverlapV W := by
  simpa only [negationOverlapN, negationOverlapBase, negationOverlapU,
    negationOverlapV, RingHom.comp_apply, RingHom.map_sub (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W),
    RingHom.map_neg (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W), RingHom.map_one (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W),
    RingHom.map_mul (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W)] using
    congrArg (negationOverlapMap W) (negationYN_formula W)

theorem negationOverlap_affine_equation : (W.map (negationOverlapBase W)).toAffine.Equation
    (negationOverlapU W * negationOverlapInvV W) (negationOverlapInvV W) := by
  have h := yCoordinateRing_equation_map W (negationOverlapYMap W)
  change (W.map (negationOverlapBase W)).toProjective.Equation
    ![negationOverlapU W, 1, negationOverlapV W] at h
  exact InputInfinityAlgebra.affine_of_yChart _ _ _ _ h (negationOverlapInvV_spec W)

def negationOverlapAffine : AffineCoordinateRing W →+* NegationOverlapRing W :=
  negationAffineLift W (negationOverlapBase W) (negationOverlapU W * negationOverlapInvV W)
    (negationOverlapInvV W) (negationOverlap_affine_equation W)
@[simp] theorem negationOverlapAffine_X : negationOverlapAffine W (affineX W) =
    negationOverlapU W * negationOverlapInvV W := negationAffineLift_X ..
@[simp] theorem negationOverlapAffine_Y : negationOverlapAffine W (affineY W) =
    negationOverlapInvV W := negationAffineLift_Y ..
@[simp] theorem negationOverlapAffine_base (a : A) :
    negationOverlapAffine W (algebraMap A (AffineCoordinateRing W) a) = negationOverlapBase W a :=
  negationAffineLift_base ..

def negationOverlapScheme : Scheme := Spec (CommRingCat.of (NegationOverlapRing W))
def negationOverlapToY : negationOverlapScheme W ⟶ negationYScheme W :=
  Spec.map (CommRingCat.ofHom (negationOverlapMap W))
def negationOverlapToAffine : negationOverlapScheme W ⟶ Spec (CommRingCat.of (AffineCoordinateRing W)) :=
  Spec.map (CommRingCat.ofHom (negationOverlapAffine W))
instance negationOverlapToY_isOpenImmersion : IsOpenImmersion (negationOverlapToY W) := by
  dsimp only [negationOverlapToY, negationOverlapMap]
  infer_instance

theorem negationOverlap_square : negationOverlapToY W ≫ negationYInclusion W =
    negationOverlapToAffine W ≫ affineChartInclusion W := by
  simp only [negationOverlapToY, negationYInclusion, negationOverlapToAffine, ← Category.assoc,
    ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (negationOverlapYMap W)) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  apply normalizedYZ_compare W
    ![negationOverlapU W, 1, negationOverlapV W]
    ![negationOverlapU W, 1, negationOverlapV W]
    1 (negationOverlapInvV W) (one_mul 1) (negationOverlapInvV_spec W)
    (fun _ _ => mul_comm _ _) (negationOverlapYMap W) (negationOverlapAffine W)
  · intro a
    exact (negationOverlapAffine_base W a).symm
  · exact (mul_one _).symm
  · exact (mul_one _).symm
  · exact negationOverlapAffine_X W
  · change negationOverlapAffine W (affineY W) = 1 * negationOverlapInvV W
    rw [one_mul]
    exact negationOverlapAffine_Y W

theorem negationOverlapToY_opensRange : (negationOverlapToY W).opensRange =
    PrimeSpectrum.basicOpen (negationYV W) := by
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (NegationOverlapRing W) (negationYV W)

theorem negationYInclusion_preimage_affine :
    negationYInclusion W ⁻¹ᵁ (affineChartInclusion W).opensRange =
      (negationOverlapToY W).opensRange := by
  rw [negationYInclusion, Scheme.Hom.comp_preimage, affineChartInclusion_opensRange,
    inputYChartInclusion_preimage_z, SpecMap_preimage_basicOpen, negationOverlapToY_opensRange]
  rfl

theorem negationOverlap_isPullback :
    IsPullback (negationOverlapToY W) (negationOverlapToAffine W)
      (negationYInclusion W) (affineChartInclusion W) :=
  (IsOpenImmersion.isPullback (negationOverlapToAffine W) (negationOverlapToY W)
    (affineChartInclusion W) (negationYInclusion W)
    (negationOverlap_square W) (negationYInclusion_preimage_affine W)).flip

/-- Literal coordinate comparison of the two negation maps on the actual overlap. -/
theorem negationOverlap_agreement :
    negationOverlapToY W ≫ negationY W ≫ negationYInclusion W =
      negationOverlapToAffine W ≫ affineNegation W ≫ affineChartInclusion W := by
  let f : YAffineRing W →+* NegationOverlapRing W :=
    (negationOverlapMap W).comp (negationYOutput W)
  let g : AffineCoordinateRing W →+* NegationOverlapRing W :=
    (negationOverlapAffine W).comp (affineNegationRingHom W)
  have hf : ((negationOverlapMap W).comp (negationYEnd W)).comp (negationYMap W) = f := by
    apply RingHom.ext
    intro r
    exact congrArg (negationOverlapMap W) (negationYEnd_map W r)
  simp only [negationOverlapToY, negationY, negationYInclusion,
    negationOverlapToAffine, affineNegation, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (((negationOverlapMap W).comp (negationYEnd W)).comp (negationYMap W))) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
      Spec.map (CommRingCat.ofHom g) ≫ affineChartInclusion W
  rw [hf]
  apply normalizedYZ_compare W
    ![negationOverlapU W, negationOverlapN W, negationOverlapV W]
    ![negationOverlapU W, negationOverlapN W, negationOverlapV W]
    (negationOverlapInvN W) (negationOverlapInvV W)
    (negationOverlapInvN_spec W) (negationOverlapInvV_spec W)
    (fun _ _ => mul_comm _ _) f g
  · intro a
    simp only [f, g, RingHom.comp_apply, negationYOutput_base,
      affineNegationRingHom_base, negationOverlapAffine_base]
    rfl
  · simp only [f, RingHom.comp_apply, negationYOutput_U, RingHom.map_mul (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W)]
    rfl
  · simp only [f, RingHom.comp_apply, negationYOutput_V, RingHom.map_mul (α := NegationYRing W) (β := NegationOverlapRing W) (negationOverlapMap W)]
    rfl
  · change g (affineX W) = negationOverlapU W * negationOverlapInvV W
    simp only [g, RingHom.comp_apply, affineNegationRingHom_X, negationOverlapAffine_X]
  · change g (affineY W) = negationOverlapN W * negationOverlapInvV W
    simp only [g, RingHom.comp_apply, affineNegationRingHom_Y, RingHom.map_sub (α := AffineCoordinateRing W) (β := NegationOverlapRing W) (negationOverlapAffine W),
      RingHom.map_neg (α := AffineCoordinateRing W) (β := NegationOverlapRing W) (negationOverlapAffine W), RingHom.map_mul (α := AffineCoordinateRing W) (β := NegationOverlapRing W) (negationOverlapAffine W),
      negationOverlapAffine_X, negationOverlapAffine_Y, negationOverlapAffine_base]
    rw [negationOverlapN_formula]
    linear_combination negationOverlapBase W W.a₃ * (negationOverlapInvV_spec W)

end VasiuICM.WeierstrassCubic
