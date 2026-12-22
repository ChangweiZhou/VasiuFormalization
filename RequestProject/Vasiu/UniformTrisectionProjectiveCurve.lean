import RequestProject.Vasiu.UniformTrisectionTower
import RequestProject.Vasiu.WeierstrassCubicTriplingScheme

/-! # The actual projective curve and marked sections of a tower level

The base is the existing ring L.S, rather than the universal coefficient
ring formed over L.S. The discriminant unit follows from the existing scaling
data, and both markings are unscaled by the existing unit lambda.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open AlgebraicGeometry CategoryTheory WeierstrassCubic
variable (L : TowerLevel)

theorem discriminant_scaling :
    L.lam ^ 12 * (L.a3 ^ 3 * (L.a1 ^ 3 - 27 * L.a3)) =
      27 * (L.al ^ 3 - 1) ^ 3 := by
  calc
    _ = (L.lam ^ 3 * L.a3) ^ 3 *
        ((L.lam * L.a1) ^ 3 - 27 * (L.lam ^ 3 * L.a3)) := by ring
    _ = _ := by rw [L.hA1, L.hA3]; ring

theorem discriminant_isUnit : IsUnit (L.a3 ^ 3 * (L.a1 ^ 3 - 27 * L.a3)) := by
  have h27 : IsUnit (27 : L.S) := by convert L.h3.pow 3 using 1; norm_num
  have h := h27.mul (L.hA.pow 3)
  rw [← L.discriminant_scaling] at h
  exact isUnit_of_mul_isUnit_right h

abbrev projectiveCurve : Scheme := projectiveScheme (Tripling.curve L.a1 L.a3)

def projectiveCurveToBase : L.projectiveCurve ⟶ Spec (CommRingCat.of L.S) :=
  structureMorphism (Tripling.curve L.a1 L.a3)

/-- The previously constructed morphism on the level's actual curve. -/
def tau : L.projectiveCurve ⟶ L.projectiveCurve :=
  Tripling.projectiveTripling L.a1 L.a3 L.discriminant_isUnit

@[reassoc] theorem tau_over : L.tau ≫ L.projectiveCurveToBase = L.projectiveCurveToBase :=
  Tripling.projectiveTripling_over L.a1 L.a3 L.discriminant_isUnit

def inverseLambda : L.S := ↑L.hlam.unit⁻¹

@[simp] theorem lambda_mul_inverse : L.lam * L.inverseLambda = 1 :=
  IsUnit.mul_val_inv L.hlam

def markedPx : L.S := L.XP * L.inverseLambda ^ 2
def markedPy : L.S := L.YP * L.inverseLambda ^ 3
def markedQx : L.S := L.XQ * L.inverseLambda ^ 2
def markedQy : L.S := L.YQ * L.inverseLambda ^ 3

private theorem unscale_equation (X Y : L.S)
    (heq : Y ^ 2 + 3 * L.al * X * Y + (L.al ^ 3 - 1) * Y = X ^ 3) :
    (Y * L.inverseLambda ^ 3) ^ 2 + L.a1 * (X * L.inverseLambda ^ 2) *
      (Y * L.inverseLambda ^ 3) + L.a3 * (Y * L.inverseLambda ^ 3) =
      (X * L.inverseLambda ^ 2) ^ 3 := by
  apply sub_eq_zero.mp
  apply (L.hlam.pow 6).mul_left_eq_zero.mp
  calc
    _ = Y ^ 2 * (L.lam * L.inverseLambda) ^ 6 +
      (L.lam * L.a1) * X * Y * (L.lam * L.inverseLambda) ^ 5 +
      (L.lam ^ 3 * L.a3) * Y * (L.lam * L.inverseLambda) ^ 3 -
      X ^ 3 * (L.lam * L.inverseLambda) ^ 6 := by ring
    _ = 0 := by rw [L.lambda_mul_inverse, L.hA1, L.hA3]; simpa using! sub_eq_zero.mpr heq

theorem markedP_equation :
    (Tripling.curve L.a1 L.a3).toAffine.Equation L.markedPx L.markedPy := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [Tripling.curve, markedPx, markedPy] using! L.unscale_equation L.XP L.YP L.eqP

theorem markedQ_equation :
    (Tripling.curve L.a1 L.a3).toAffine.Equation L.markedQx L.markedQy := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [Tripling.curve, markedQx, markedQy] using! L.unscale_equation L.XQ L.YQ L.eqQ

/-- Evaluation on the actual affine quotient, used for the two existing markings. -/
def markedAffineEvaluation (x y : L.S)
    (h : (Tripling.curve L.a1 L.a3).toAffine.Equation x y) :
    AffineCoordinateRing (Tripling.curve L.a1 L.a3) →+* L.S :=
  Ideal.Quotient.lift _ (Polynomial.evalEvalRingHom x y) (by
      intro p hp
      have hle : affineIdeal (Tripling.curve L.a1 L.a3) ≤
          RingHom.ker (Polynomial.evalEvalRingHom x y) := by
        rw [affineIdeal, Ideal.span_le]
        intro q hq
        rcases Set.mem_singleton_iff.mp hq with rfl
        exact h
      exact hle hp)

/-- The existing scaled P marking as an actual section on the original projective curve. -/
def markedPSection : Spec (CommRingCat.of L.S) ⟶ L.projectiveCurve :=
  Spec.map (CommRingCat.ofHom ((L.markedAffineEvaluation _ _ L.markedP_equation).comp
    (chartToAffine (Tripling.curve L.a1 L.a3)))) ≫ zChartInclusion (Tripling.curve L.a1 L.a3)

def markedQSection : Spec (CommRingCat.of L.S) ⟶ L.projectiveCurve :=
  Spec.map (CommRingCat.ofHom ((L.markedAffineEvaluation _ _ L.markedQ_equation).comp
    (chartToAffine (Tripling.curve L.a1 L.a3)))) ≫ zChartInclusion (Tripling.curve L.a1 L.a3)

@[simp] theorem markedAffineEvaluation_base (x y a : L.S)
    (h : (Tripling.curve L.a1 L.a3).toAffine.Equation x y) :
    L.markedAffineEvaluation x y h
      (algebraMap L.S (AffineCoordinateRing (Tripling.curve L.a1 L.a3)) a) = a := by
  change (Polynomial.evalEvalRingHom x y) (Polynomial.C (Polynomial.C a)) = a
  simp

@[reassoc] theorem markedPSection_over : L.markedPSection ≫ L.projectiveCurveToBase = 𝟙 _ := by
  rw [markedPSection, projectiveCurveToBase, Category.assoc, zChartInclusion_over,
    ← Spec.map_comp]
  have he : CommRingCat.ofHom (zChartBaseMap (Tripling.curve L.a1 L.a3)) ≫
      CommRingCat.ofHom ((L.markedAffineEvaluation _ _ L.markedP_equation).comp
        (chartToAffine (Tripling.curve L.a1 L.a3))) = 𝟙 (CommRingCat.of L.S) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change L.markedAffineEvaluation _ _ L.markedP_equation
      (chartToAffine (Tripling.curve L.a1 L.a3) (zChartBaseMap (Tripling.curve L.a1 L.a3) a)) = a
    rw [chartToAffine_base, markedAffineEvaluation_base]
  rw [he, Spec.map_id]

@[reassoc] theorem markedQSection_over : L.markedQSection ≫ L.projectiveCurveToBase = 𝟙 _ := by
  rw [markedQSection, projectiveCurveToBase, Category.assoc, zChartInclusion_over,
    ← Spec.map_comp]
  have he : CommRingCat.ofHom (zChartBaseMap (Tripling.curve L.a1 L.a3)) ≫
      CommRingCat.ofHom ((L.markedAffineEvaluation _ _ L.markedQ_equation).comp
        (chartToAffine (Tripling.curve L.a1 L.a3))) = 𝟙 (CommRingCat.of L.S) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change L.markedAffineEvaluation _ _ L.markedQ_equation
      (chartToAffine (Tripling.curve L.a1 L.a3) (zChartBaseMap (Tripling.curve L.a1 L.a3) a)) = a
    rw [chartToAffine_base, markedAffineEvaluation_base]
  rw [he, Spec.map_id]

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.discriminant_isUnit
#print axioms VasiuICM.UniformTrisection.TowerLevel.markedPSection
