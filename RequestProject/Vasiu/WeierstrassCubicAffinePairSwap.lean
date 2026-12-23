import RequestProject.Vasiu.WeierstrassCubicAffineAddition
import RequestProject.Vasiu.WeierstrassCubicClearedSymmetryAlgebra

/-! # The actual affine input swap and its cleared cross minors

The map is induced by the tensor-factor commutation isomorphism. The identities
below hold over an arbitrary commutative coefficient ring. They compare actual
coordinate triples, including the change in the tangent denominator under swap.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Tensor-factor swap on the actual affine-pair coordinate ring. -/
def affinePairSwapRingEquiv : SecantPairRing W ≃ₐ[A] SecantPairRing W :=
  Algebra.TensorProduct.comm A (AffineCoordinateRing W) (AffineCoordinateRing W)

def affinePairSwapRingHom : SecantPairRing W →+* SecantPairRing W :=
  (affinePairSwapRingEquiv W).toRingHom

@[simp] theorem affinePairSwapRingHom_left (a : AffineCoordinateRing W) :
    affinePairSwapRingHom W (tangentPairLeft W a) = tangentPairRight W a := rfl

@[simp] theorem affinePairSwapRingHom_right (a : AffineCoordinateRing W) :
    affinePairSwapRingHom W (tangentPairRight W a) = tangentPairLeft W a := rfl

@[simp] theorem affinePairSwapRingHom_base (a : A) :
    affinePairSwapRingHom W (algebraMap A (SecantPairRing W) a) =
      algebraMap A (SecantPairRing W) a := (affinePairSwapRingEquiv W).commutes a

@[simp] theorem affinePairSwapRingHom_involutive (a : SecantPairRing W) :
    affinePairSwapRingHom W (affinePairSwapRingHom W a) = a := by
  simpa only [affinePairSwapRingHom, affinePairSwapRingEquiv,
    Algebra.TensorProduct.comm_symm] using!
    (Algebra.TensorProduct.comm A (AffineCoordinateRing W)
      (AffineCoordinateRing W)).symm_apply_apply a

/-- The scheme map exchanging the two universal affine input points. -/
def affinePairSwap : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    Spec (CommRingCat.of (SecantPairRing W)) :=
  Spec.map (CommRingCat.ofHom (affinePairSwapRingHom W))

@[reassoc (attr := simp)] theorem affinePairSwap_involutive :
    affinePairSwap W ≫ affinePairSwap W = 𝟙 _ := by
  rw [affinePairSwap, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact affinePairSwapRingHom_involutive W a

@[reassoc] theorem affinePairSwap_left :
    affinePairSwap W ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W)) =
      Spec.map (CommRingCat.ofHom (tangentPairRight W)) := by
  rw [affinePairSwap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact affinePairSwapRingHom_left W a

@[reassoc] theorem affinePairSwap_right :
    affinePairSwap W ≫ Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      Spec.map (CommRingCat.ofHom (tangentPairLeft W)) := by
  rw [affinePairSwap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact affinePairSwapRingHom_right W a

@[reassoc] private theorem swapAffinePairInclusion_fst :
    affinePairOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫ affineChartInclusion W := by
  rw [affinePairOpenInclusion, Category.assoc]
  change (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    (pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
      (𝟙 (Spec (CommRingCat.of A)))
      (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
      (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)) ≫
        pullback.fst _ _ = _
  simp only [pullback.map, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rfl

@[reassoc] private theorem swapAffinePairInclusion_snd :
    affinePairOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (tangentPairRight W)) ≫ affineChartInclusion W := by
  rw [affinePairOpenInclusion, Category.assoc]
  change (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    (pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
      (𝟙 (Spec (CommRingCat.of A)))
      (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
      (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)) ≫
        pullback.snd _ _ = _
  simp only [pullback.map, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

/-- The genuine projective-pair transposition. -/
def projectivePairSwap : pullback (structureMorphism W) (structureMorphism W) ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSymmetry (structureMorphism W) (structureMorphism W)).hom

/-- The tensor-factor swap agrees with the product transposition on the actual
affine-pair open in the projective square. -/
@[reassoc] theorem affinePairSwap_inclusion :
    affinePairSwap W ≫ affinePairOpenInclusion W =
      affinePairOpenInclusion W ≫ projectivePairSwap W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, swapAffinePairInclusion_fst,
      projectivePairSwap, pullbackSymmetry_hom_comp_fst,
      affinePairSwap_left_assoc, swapAffinePairInclusion_snd]
  · simp only [Category.assoc, swapAffinePairInclusion_snd,
      projectivePairSwap, pullbackSymmetry_hom_comp_snd,
      affinePairSwap_right_assoc, swapAffinePairInclusion_fst]

@[simp] theorem affinePairSwapRingHom_secantDifference :
    affinePairSwapRingHom W (secantDifference W) = -(secantDifference W) := by
  change affinePairSwapRingHom W
      (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) =
    -(tangentPairLeft W (affineX W) - tangentPairRight W (affineX W))
  rw [RingHom.map_sub (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), affinePairSwapRingHom_left, affinePairSwapRingHom_right, neg_sub]

private theorem swap_denominator_formula {R : Type*} [CommRing R]
    (a b x₁ x₂ y₁ y₂ : R) :
    y₂ + y₁ + a * x₁ + b = (y₁ + y₂ + a * x₂ + b) + a * (x₁ - x₂) := by ring

private theorem swap_numerator_formula {R : Type*} [CommRing R]
    (a b c x₁ x₂ y₁ y₂ : R) :
    x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + b * (x₂ + x₁) + c - a * y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + b * (x₁ + x₂) + c - a * y₁) +
        a * (y₁ - y₂) := by ring

theorem affinePairSwapRingHom_tangentDenominator :
    affinePairSwapRingHom W (tangentDenominator W) = tangentDenominator W +
      algebraMap A (SecantPairRing W) W.a₁ * secantDifference W := by
  simp only [tangentDenominator, RingHom.map_add (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), RingHom.map_mul (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), affinePairSwapRingHom_left,
    affinePairSwapRingHom_right, affinePairSwapRingHom_base]
  exact swap_denominator_formula _ _ _ _ _ _

theorem affinePairSwapRingHom_tangentNumerator :
    affinePairSwapRingHom W (tangentNumerator W) = tangentNumerator W +
      algebraMap A (SecantPairRing W) W.a₁ *
        (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) := by
  simp only [tangentNumerator, RingHom.map_add (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), RingHom.map_sub (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), RingHom.map_mul (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), RingHom.map_pow (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W),
    affinePairSwapRingHom_left, affinePairSwapRingHom_right, affinePairSwapRingHom_base]
  exact swap_numerator_formula _ _ _ _ _ _ _

theorem affinePairSwapRingHom_clearedAdditionCoordinates
    (d q : SecantPairRing W) (i : Fin 3) :
    affinePairSwapRingHom W (clearedAdditionCoordinates W d q i) =
      clearedAdditionPolynomialTriple
        (algebraMap A (SecantPairRing W) W.a₁)
        (algebraMap A (SecantPairRing W) W.a₂)
        (algebraMap A (SecantPairRing W) W.a₃)
        (tangentPairRight W (affineX W)) (tangentPairLeft W (affineX W))
        (tangentPairRight W (affineY W))
        (affinePairSwapRingHom W d) (affinePairSwapRingHom W q) i := by
  rw [clearedAdditionCoordinates_eq_polynomialTriple,
    clearedAdditionPolynomialTriple_map]
  simp only [affinePairSwapRingHom_left, affinePairSwapRingHom_right,
    affinePairSwapRingHom_base]

private theorem swap_secant_line {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ : R) :
    (x₂ - x₁) * (y₁ - y₂) = (y₂ - y₁) * (x₁ - x₂) := by ring

theorem affinePairSwapRingHom_clearedSecantCoordinates (i : Fin 3) :
    affinePairSwapRingHom W (clearedSecantCoordinates W i) =
      -(clearedSecantCoordinates W i) := by
  rw [clearedSecantCoordinates, affinePairSwapRingHom_clearedAdditionCoordinates,
    affinePairSwapRingHom_secantDifference, RingHom.map_sub (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W),
    affinePairSwapRingHom_left, affinePairSwapRingHom_right]
  rw [show tangentPairRight W (affineY W) - tangentPairLeft W (affineY W) =
    -(tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) from
      (neg_sub _ _).symm]
  rw [clearedAdditionPolynomialTriple_neg_pair]
  have hline :
      (tangentPairRight W (affineX W) - tangentPairLeft W (affineX W)) *
          (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) =
        (tangentPairRight W (affineY W) - tangentPairLeft W (affineY W)) *
          secantDifference W :=
    swap_secant_line (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
      (tangentPairLeft W (affineY W)) (tangentPairRight W (affineY W))
  rw [clearedAdditionPolynomialTriple_swap_points
    (algebraMap A (SecantPairRing W) W.a₁)
    (algebraMap A (SecantPairRing W) W.a₂)
    (algebraMap A (SecantPairRing W) W.a₃)
    (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
    (tangentPairLeft W (affineY W)) (tangentPairRight W (affineY W))
    (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) hline]
  rfl

theorem affinePairSwap_tangent_slope_relation :
    tangentDenominator W * affinePairSwapRingHom W (tangentNumerator W) =
      tangentNumerator W * affinePairSwapRingHom W (tangentDenominator W) := by
  rw [affinePairSwapRingHom_tangentDenominator, affinePairSwapRingHom_tangentNumerator]
  exact clearedSlope_shift_cross _ _ _ _ _ (clearedSecantTangent_slope_relation W)

theorem affinePairSwap_tangent_line_relation :
    (tangentPairRight W (affineX W) - tangentPairLeft W (affineX W)) *
        affinePairSwapRingHom W (tangentNumerator W) =
      (tangentPairRight W (affineY W) - tangentPairLeft W (affineY W)) *
        affinePairSwapRingHom W (tangentDenominator W) := by
  have h := congrArg (affinePairSwapRingHom W) (tangentPair_divided_difference W)
  simp only [RingHom.map_sub (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), RingHom.map_mul (α := SecantPairRing W) (β := SecantPairRing W)
      (affinePairSwapRingHom W), affinePairSwapRingHom_left,
    affinePairSwapRingHom_right] at h
  have hn := congrArg (fun z : SecantPairRing W => -z) h.symm
  simpa only [← neg_mul, neg_sub] using! hn

/-- Actual tangent triples have zero cross minors against swapped inputs. -/
theorem clearedTangentCoordinates_cross_swap (i j : Fin 3) :
    clearedTangentCoordinates W i * affinePairSwapRingHom W (clearedTangentCoordinates W j) =
      clearedTangentCoordinates W j * affinePairSwapRingHom W (clearedTangentCoordinates W i) := by
  simp only [clearedTangentCoordinates]
  rw [affinePairSwapRingHom_clearedAdditionCoordinates,
    affinePairSwapRingHom_clearedAdditionCoordinates,
    clearedAdditionCoordinates_eq_polynomialTriple]
  exact clearedAdditionPolynomialTriple_cross_swapped _ _ _ _ _ _ _ _ _ _ _
    (affinePairSwap_tangent_slope_relation W) (affinePairSwap_tangent_line_relation W) i j

private theorem neg_cross {R : Type*} [CommRing R] (a b c d : R)
    (h : a * d = b * c) : a * (-d) = b * (-c) := by
  simpa only [mul_neg] using! congrArg (fun z : R => -z) h

theorem clearedSecantCoordinates_cross_swap (i j : Fin 3) :
    clearedSecantCoordinates W i * affinePairSwapRingHom W (clearedSecantCoordinates W j) =
      clearedSecantCoordinates W j * affinePairSwapRingHom W (clearedSecantCoordinates W i) := by
  rw [affinePairSwapRingHom_clearedSecantCoordinates,
    affinePairSwapRingHom_clearedSecantCoordinates]
  exact neg_cross _ _ _ _ (mul_comm _ _)

theorem clearedTangentSecantCoordinates_cross_swap (i j : Fin 3) :
    clearedTangentCoordinates W i * affinePairSwapRingHom W (clearedSecantCoordinates W j) =
      clearedTangentCoordinates W j * affinePairSwapRingHom W (clearedSecantCoordinates W i) := by
  rw [affinePairSwapRingHom_clearedSecantCoordinates,
    affinePairSwapRingHom_clearedSecantCoordinates]
  apply neg_cross
  simpa only [mul_comm] using! clearedSecantTangent_cross W j i

theorem clearedSecantTangentCoordinates_cross_swap (i j : Fin 3) :
    clearedSecantCoordinates W i * affinePairSwapRingHom W (clearedTangentCoordinates W j) =
      clearedSecantCoordinates W j * affinePairSwapRingHom W (clearedTangentCoordinates W i) := by
  have h := congrArg (affinePairSwapRingHom W)
    (clearedTangentSecantCoordinates_cross_swap W j i)
  simp only [RingHom.map_mul (α := SecantPairRing W) (β := SecantPairRing W)
    (affinePairSwapRingHom W), affinePairSwapRingHom_involutive] at h
  simpa only [mul_comm] using! h

/-- A uniform choice of the two actual triples, indexed by tangent/secant. -/
def affineAdditionTriple : Bool → Fin 3 → SecantPairRing W
  | false => clearedSecantCoordinates W
  | true => clearedTangentCoordinates W

def affineAdditionDenominator : Bool → SecantPairRing W
  | false => secantDifference W
  | true => tangentDenominator W

def affineAdditionNumerator : Bool → SecantPairRing W
  | false => tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)
  | true => tangentNumerator W

theorem affineAdditionTriple_eq_polynomialTriple (b : Bool) :
    affineAdditionTriple W b = clearedAdditionPolynomialTriple
      (algebraMap A (SecantPairRing W) W.a₁)
      (algebraMap A (SecantPairRing W) W.a₂)
      (algebraMap A (SecantPairRing W) W.a₃)
      (tangentPairLeft W (affineX W)) (tangentPairRight W (affineX W))
      (tangentPairLeft W (affineY W))
      (affineAdditionDenominator W b) (affineAdditionNumerator W b) := by
  cases b <;> rfl

/-- Public polynomial bridge after any ring map out of the actual pair ring. -/
theorem affineAdditionTriple_map {R : Type u} [CommRing R]
    (f : SecantPairRing W →+* R) (b : Bool) (i : Fin 3) :
    f (affineAdditionTriple W b i) = clearedAdditionPolynomialTriple
      (f (algebraMap A (SecantPairRing W) W.a₁))
      (f (algebraMap A (SecantPairRing W) W.a₂))
      (f (algebraMap A (SecantPairRing W) W.a₃))
      (f (tangentPairLeft W (affineX W))) (f (tangentPairRight W (affineX W)))
      (f (tangentPairLeft W (affineY W)))
      (f (affineAdditionDenominator W b)) (f (affineAdditionNumerator W b)) i := by
  rw [affineAdditionTriple_eq_polynomialTriple, clearedAdditionPolynomialTriple_map]

/-- Every actual triple has zero cross minors against every swapped triple. -/
theorem affineAdditionTriple_cross_swap (p q : Bool) (i j : Fin 3) :
    affineAdditionTriple W p i * affinePairSwapRingHom W (affineAdditionTriple W q j) =
      affineAdditionTriple W p j * affinePairSwapRingHom W (affineAdditionTriple W q i) := by
  cases p <;> cases q
  · exact clearedSecantCoordinates_cross_swap W i j
  · exact clearedSecantTangentCoordinates_cross_swap W i j
  · exact clearedTangentSecantCoordinates_cross_swap W i j
  · exact clearedTangentCoordinates_cross_swap W i j

end VasiuICM.WeierstrassCubic
