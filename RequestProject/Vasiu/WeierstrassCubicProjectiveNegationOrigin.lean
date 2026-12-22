import RequestProject.Vasiu.WeierstrassCubicProjectiveNegation
import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart

/-! # The actual zero section is fixed by projective negation -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

@[simp] theorem yOriginRingHom_negationDenominator :
    yOriginRingHom W (negationYDenominator W) = -1 := by
  simp only [negationYDenominator,
    RingHom.map_sub (α := YAffineRing W) (β := A) (yOriginRingHom W),
    RingHom.map_neg (α := YAffineRing W) (β := A) (yOriginRingHom W),
    RingHom.map_one (α := YAffineRing W) (β := A) (yOriginRingHom W),
    RingHom.map_mul (α := YAffineRing W) (β := A) (yOriginRingHom W),
    yOriginRingHom_U, yOriginRingHom_V, mul_zero, sub_zero]

def negationOriginRingHom : NegationYRing W →+* A :=
  Localization.awayLift (yOriginRingHom W) (negationYDenominator W)
    (by rw [yOriginRingHom_negationDenominator]; exact isUnit_one.neg)

@[simp] theorem negationOriginRingHom_map (r : YAffineRing W) :
    negationOriginRingHom W (negationYMap W r) = yOriginRingHom W r := by
  unfold negationOriginRingHom negationYMap
  exact IsLocalization.Away.lift_eq _ _ _

theorem negationOriginRingHom_output :
    (negationOriginRingHom W).comp (negationYOutput W) = yOriginRingHom W := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change negationOriginRingHom W (negationYOutput W
        ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
      rw [negationYOutput_base]
      exact negationOriginRingHom_map W _
    · change negationOriginRingHom W (negationYOutput W (affineU W)) = yOriginRingHom W (affineU W)
      rw [negationYOutput_U, map_mul, yOriginRingHom_U]
      change negationOriginRingHom W (negationYMap W (affineU W)) * _ = 0
      rw [negationOriginRingHom_map, yOriginRingHom_U, zero_mul]
  · change negationOriginRingHom W (negationYOutput W (affineV W)) = yOriginRingHom W (affineV W)
    rw [negationYOutput_V, map_mul, yOriginRingHom_V]
    change negationOriginRingHom W (negationYMap W (affineV W)) * _ = 0
    rw [negationOriginRingHom_map, yOriginRingHom_V, zero_mul]

theorem negationOriginRingHom_end :
    (negationOriginRingHom W).comp (negationYEnd W) = negationOriginRingHom W := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (negationYDenominator W))
  apply RingHom.ext
  intro r
  change negationOriginRingHom W (negationYEnd W (negationYMap W r)) =
    negationOriginRingHom W (negationYMap W r)
  rw [negationYEnd_map, negationOriginRingHom_map]
  exact DFunLike.congr_fun (negationOriginRingHom_output W) r

def negationOriginLift : Spec (CommRingCat.of A) ⟶ negationYScheme W :=
  Spec.map (CommRingCat.ofHom (negationOriginRingHom W))

@[reassoc] theorem negationOriginLift_factor :
    negationOriginLift W ≫ negationYInclusion W = yOriginSection W := by
  simp only [negationOriginLift, negationYInclusion, yOriginSection,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (negationOriginRingHom_map W)

@[reassoc] theorem negationOriginLift_negation :
    negationOriginLift W ≫ negationY W = negationOriginLift W := by
  simp only [negationOriginLift, negationY, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact negationOriginRingHom_end W

@[reassoc] theorem projectiveNegation_origin :
    yOriginSection W ≫ projectiveNegation W = yOriginSection W := by
  rw [← negationOriginLift_factor W, Category.assoc, projectiveNegation_y,
    ← Category.assoc, negationOriginLift_negation]

end VasiuICM.WeierstrassCubic
