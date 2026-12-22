import RequestProject.Vasiu.WeierstrassCubicInputInfinityOverlapGeometry

/-! # The old affine addition on D(v) inside the Y×Z input spectrum -/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev InputInfinityAffineRing := Localization.Away (inputInfinityPairLeft W (affineV W))

def inputInfinityAffineMap : InputInfinityPairRing W →+* InputInfinityAffineRing W :=
  algebraMap _ _

def inputInfinityAffineBase : A →+* InputInfinityAffineRing W :=
  (inputInfinityAffineMap W).comp (algebraMap A (InputInfinityPairRing W))

def inputInfinityAffineLeft : YAffineRing W →+* InputInfinityAffineRing W :=
  (inputInfinityAffineMap W).comp (inputInfinityPairLeft W)

def inputInfinityAffineRight : AffineCoordinateRing W →+* InputInfinityAffineRing W :=
  (inputInfinityAffineMap W).comp (inputInfinityPairRight W)

@[simp] theorem inputInfinityAffineLeft_base (a : A) :
    inputInfinityAffineLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = inputInfinityAffineBase W a := by
  simp only [inputInfinityAffineLeft, inputInfinityAffineBase,
    RingHom.comp_apply, inputInfinityPairLeft_base]

@[simp] theorem inputInfinityAffineRight_base (a : A) :
    inputInfinityAffineRight W (algebraMap A (AffineCoordinateRing W) a) =
      inputInfinityAffineBase W a := by
  simp only [inputInfinityAffineRight, inputInfinityAffineBase,
    RingHom.comp_apply, inputInfinityPairRight_base]

def inputInfinityAffineU := inputInfinityAffineLeft W (affineU W)
def inputInfinityAffineV := inputInfinityAffineLeft W (affineV W)

def inputInfinityAffineInv : InputInfinityAffineRing W :=
  IsLocalization.Away.invSelf (S := InputInfinityAffineRing W)
    (inputInfinityPairLeft W (affineV W))

theorem inputInfinityAffineInv_spec :
    inputInfinityAffineV W * inputInfinityAffineInv W = 1 :=
  IsLocalization.Away.mul_invSelf (S := InputInfinityAffineRing W)
    (inputInfinityPairLeft W (affineV W))

theorem inputInfinityAffineFirst_equation :
    (W.map (inputInfinityAffineBase W)).toAffine.Equation
      (inputInfinityAffineU W * inputInfinityAffineInv W) (inputInfinityAffineInv W) := by
  have h := yCoordinateRing_equation_map W (inputInfinityAffineLeft W)
  have hb : (inputInfinityAffineLeft W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      inputInfinityAffineBase W := RingHom.ext (inputInfinityAffineLeft_base W)
  rw [hb] at h
  exact InputInfinityAlgebra.affine_of_yChart _ _ _ _ h (inputInfinityAffineInv_spec W)

private theorem inputInfinityAffineFirst_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (inputInfinityAffineBase W)
        (inputInfinityAffineU W * inputInfinityAffineInv W)) (inputInfinityAffineInv W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact inputInfinityAffineFirst_equation W

def inputInfinityAffineFirst : AffineCoordinateRing W →+* InputInfinityAffineRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (inputInfinityAffineBase W)
      (inputInfinityAffineU W * inputInfinityAffineInv W))
    (inputInfinityAffineInv W) (inputInfinityAffineFirst_relation W)

@[simp] theorem inputInfinityAffineFirst_X :
    inputInfinityAffineFirst W (affineX W) = inputInfinityAffineU W * inputInfinityAffineInv W := by
  change AdjoinRoot.lift _ _ (inputInfinityAffineFirst_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem inputInfinityAffineFirst_Y :
    inputInfinityAffineFirst W (affineY W) = inputInfinityAffineInv W := by
  change AdjoinRoot.lift _ _ (inputInfinityAffineFirst_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem inputInfinityAffineFirst_base (a : A) :
    inputInfinityAffineFirst W (algebraMap A (AffineCoordinateRing W) a) =
      inputInfinityAffineBase W a := by
  change AdjoinRoot.lift _ _ (inputInfinityAffineFirst_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def inputInfinityAffineFirstAlg : AffineCoordinateRing W →ₐ[A] InputInfinityAffineRing W where
  __ := inputInfinityAffineFirst W
  commutes' := inputInfinityAffineFirst_base W

private def inputInfinityAffineSecondAlg : AffineCoordinateRing W →ₐ[A] InputInfinityAffineRing W where
  __ := inputInfinityAffineRight W
  commutes' := inputInfinityAffineRight_base W

def inputInfinityAffinePair : SecantPairRing W →+* InputInfinityAffineRing W :=
  (Algebra.TensorProduct.lift (inputInfinityAffineFirstAlg W)
    (inputInfinityAffineSecondAlg W) (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem inputInfinityAffinePair_left (r : AffineCoordinateRing W) :
    inputInfinityAffinePair W (tangentPairLeft W r) = inputInfinityAffineFirst W r := by
  change Algebra.TensorProduct.lift (inputInfinityAffineFirstAlg W)
    (inputInfinityAffineSecondAlg W) (fun _ _ => mul_comm _ _) (r ⊗ₜ[A] 1) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] theorem inputInfinityAffinePair_right (r : AffineCoordinateRing W) :
    inputInfinityAffinePair W (tangentPairRight W r) = inputInfinityAffineRight W r := by
  change Algebra.TensorProduct.lift (inputInfinityAffineFirstAlg W)
    (inputInfinityAffineSecondAlg W) (fun _ _ => mul_comm _ _) (1 ⊗ₜ[A] r) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

@[simp] theorem inputInfinityAffinePair_base (a : A) :
    inputInfinityAffinePair W (algebraMap A (SecantPairRing W) a) = inputInfinityAffineBase W a := by
  change inputInfinityAffinePair W
    (tangentPairLeft W (algebraMap A (AffineCoordinateRing W) a)) = _
  rw [inputInfinityAffinePair_left, inputInfinityAffineFirst_base]

@[simp] theorem inputInfinityOverlapFromV_base (a : A) :
    inputInfinityOverlapFromV W (inputInfinityAffineBase W a) = inputInfinityOverlapBase W a :=
  inputInfinityOverlapFromV_pair W (algebraMap A (InputInfinityPairRing W) a)

theorem inputInfinityOverlapFromV_first :
    (inputInfinityOverlapFromV W).comp (inputInfinityAffineFirst W) = inputInfinityOverlapFirst W := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change inputInfinityOverlapFromV W
        (inputInfinityAffineFirst W (algebraMap A (AffineCoordinateRing W) a)) =
          inputInfinityOverlapFirst W (algebraMap A (AffineCoordinateRing W) a)
      rw [inputInfinityAffineFirst_base, inputInfinityOverlapFirst_base,
        inputInfinityOverlapFromV_base]
    · change inputInfinityOverlapFromV W (inputInfinityAffineFirst W (affineX W)) =
        inputInfinityOverlapFirst W (affineX W)
      rw [inputInfinityAffineFirst_X, inputInfinityOverlapFirst_X,
        RingHom.map_mul (α := InputInfinityAffineRing W) (β := InputInfinityOverlapRing W)
          (inputInfinityOverlapFromV W)]
      change inputInfinityOverlapFromV W
        (algebraMap (InputInfinityPairRing W) (InputInfinityAffineRing W)
          (inputInfinityPairLeft W (affineU W))) * inputInfinityOverlapInvV W = _
      rw [inputInfinityOverlapFromV_pair]
      rfl
  · change inputInfinityOverlapFromV W (inputInfinityAffineFirst W (affineY W)) =
      inputInfinityOverlapFirst W (affineY W)
    rw [inputInfinityAffineFirst_Y, inputInfinityOverlapFirst_Y]
    rfl

/-- The two actual affine-pair maps agree after restricting D(v) to D(vE). -/
theorem inputInfinityOverlapFromV_affinePair :
    (inputInfinityOverlapFromV W).comp (inputInfinityAffinePair W) = inputInfinityOverlapPair W := by
  apply Algebra.TensorProduct.ringHom_ext
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)
    (C := InputInfinityOverlapRing W)
  · apply RingHom.ext
    intro r
    change inputInfinityOverlapFromV W (inputInfinityAffinePair W (tangentPairLeft W r)) =
      inputInfinityOverlapPair W (tangentPairLeft W r)
    rw [inputInfinityAffinePair_left, inputInfinityOverlapPair_left]
    exact DFunLike.congr_fun (inputInfinityOverlapFromV_first W) r
  · apply RingHom.ext
    intro r
    change inputInfinityOverlapFromV W (inputInfinityAffinePair W (tangentPairRight W r)) =
      inputInfinityOverlapPair W (tangentPairRight W r)
    rw [inputInfinityAffinePair_right, inputInfinityOverlapPair_right]
    exact inputInfinityOverlapFromV_pair W (inputInfinityPairRight W r)

def inputInfinityAffineScheme : Scheme := Spec (CommRingCat.of (InputInfinityAffineRing W))

def inputInfinityAffineInclusion : inputInfinityAffineScheme W ⟶
    Spec (CommRingCat.of (InputInfinityPairRing W)) :=
  Spec.map (CommRingCat.ofHom (inputInfinityAffineMap W))

instance inputInfinityAffineInclusion_isOpenImmersion :
    IsOpenImmersion (inputInfinityAffineInclusion W) := by
  dsimp only [inputInfinityAffineInclusion, inputInfinityAffineMap]
  infer_instance

def inputInfinityNewInclusion : inputInfinityScheme W ⟶
    Spec (CommRingCat.of (InputInfinityPairRing W)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)))

instance inputInfinityNewInclusion_isOpenImmersion : IsOpenImmersion (inputInfinityNewInclusion W) := by
  dsimp only [inputInfinityNewInclusion]
  infer_instance

def inputInfinityOverlapToV : inputInfinityOverlapScheme W ⟶ inputInfinityAffineScheme W :=
  Spec.map (CommRingCat.ofHom (inputInfinityOverlapFromV W))

def inputInfinityAffineSum [W.IsElliptic] : inputInfinityAffineScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (inputInfinityAffinePair W)) ≫ affinePairSum W

theorem inputInfinityAffineSum_overlap [W.IsElliptic] :
    inputInfinityOverlapToV W ≫ inputInfinityAffineSum W =
      inputInfinityOverlapToNew W ≫ inputInfinitySum W := by
  rw [inputInfinityOverlap_affinePairSum]
  simp only [inputInfinityOverlapToV, inputInfinityAffineSum,
    inputInfinityOverlapToAffine, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((inputInfinityOverlapFromV W).comp (inputInfinityAffinePair W))) ≫ affinePairSum W = _
  rw [inputInfinityOverlapFromV_affinePair]

private def affineRestrictionPairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

@[reassoc] theorem affinePairOpenInclusion_toBase :
    affinePairOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W =
        Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) := by
  change (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    affineRestrictionPairInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W = _
  simp only [affineRestrictionPairInclusion, pullback.map, Category.assoc, pullback.lift_fst_assoc,
    affineChartInclusion_over, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem inputInfinityAffineSum_over [W.IsElliptic] :
    inputInfinityAffineSum W ≫ structureMorphism W =
      inputInfinityAffineInclusion W ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))) := by
  simp only [inputInfinityAffineSum, Category.assoc, affinePairSum_over,
    affinePairOpenInclusion_toBase, inputInfinityAffineInclusion, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact inputInfinityAffinePair_base W

@[reassoc] theorem inputInfinityNewSum_over :
    inputInfinitySum W ≫ structureMorphism W =
      inputInfinityNewInclusion W ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))) := by
  rw [inputInfinitySum_over, inputInfinityOpenInclusion_over]
  simp only [inputInfinityNewInclusion, ← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic
