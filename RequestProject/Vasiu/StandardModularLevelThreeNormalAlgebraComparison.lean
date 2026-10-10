import RequestProject.Vasiu.StandardModularLevelThreeNormalAlgebraPoints
import RequestProject.Vasiu.StandardModularLevelThreeNormalRepresentation

/-!
# An algebra isomorphism between the two explicit level-three presentations

The independently presented normalized coordinate ring is isomorphic, as an
`R`-algebra, to the original `B,C` quotient-localization. The two algebra maps
are evaluations at the already constructed universal parameters. Generator
identities and the proved original representation theorem establish that
they are mutually inverse. The comparison preserves the normalized
Weierstrass coefficients and the marked coordinate `(D,D)`.

This is a comparison of explicit presentations. It makes no claim that
arbitrary elliptic families locally admit these presentations, nor any
canonical Shimura or descent identification.
-/

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM.StandardModularIntegralLevelThree

open StandardModularLevelThreeNormalInverse

variable (R : Type) [CommRing R]

/-- Send `A,D` to the actual normalized coefficients of the original family. -/
def normalToOriginal : NormalCoordinateRing R →ₐ[R] CoordinateRing R :=
  normalAlgebraEval R (normalParameters R)

/-- Send `B,C` to their explicit inverse coordinates in the independent normal ring. -/
def originalToNormal : CoordinateRing R →ₐ[R] NormalCoordinateRing R :=
  normalParameterEval R (normalUniversalParameters R)

@[simp] theorem normalToOriginal_a :
    normalToOriginal R (normalACoord R) = (normalCurve R).a₁ :=
  normalAlgebraEval_aCoord R _

@[simp] theorem normalToOriginal_b :
    normalToOriginal R (normalBCoord R) = (normalCurve R).a₃ :=
  normalAlgebraEval_bCoord R _

@[simp] theorem normalToOriginal_d :
    normalToOriginal R (normalDCoord R) = normalSecondCoord R :=
  normalAlgebraEval_dCoord R _

@[simp] theorem originalToNormal_a1 :
    originalToNormal R (normalCurve R).a₁ = normalACoord R :=
  normalParameterEval_a1 R _

@[simp] theorem originalToNormal_a3 :
    originalToNormal R (normalCurve R).a₃ = normalBCoord R :=
  normalParameterEval_a3 R _

@[simp] theorem originalToNormal_d :
    originalToNormal R (normalSecondCoord R) = normalDCoord R :=
  normalParameterEval_d R _

theorem originalToNormal_bCoord :
    originalToNormal R (bCoord R) = (normalUniversalParameters R).originalB :=
  normalParameterEval_bCoord R _

theorem originalToNormal_cCoord :
    originalToNormal R (cCoord R) = (normalUniversalParameters R).originalC :=
  normalParameterEval_cCoord R _

/-- The direct normalized generators are fixed by the composite. -/
theorem originalToNormal_comp_normalToOriginal :
    (originalToNormal R).comp (normalToOriginal R) =
      AlgHom.id R (NormalCoordinateRing R) := by
  apply normalAlgebraHom_ext R <;> simp

/-- The proved original representation theorem detects the reverse composite. -/
theorem normalToOriginal_comp_originalToNormal :
    (normalToOriginal R).comp (originalToNormal R) =
      AlgHom.id R (CoordinateRing R) := by
  apply (normalParameterEquiv R).injective
  apply Parameters.ext
  · change normalToOriginal R (originalToNormal R (normalCurve R).a₁) =
      (normalCurve R).a₁
    rw [originalToNormal_a1, normalToOriginal_a]
  · change normalToOriginal R (originalToNormal R (normalCurve R).a₃) =
      (normalCurve R).a₃
    rw [originalToNormal_a3, normalToOriginal_b]
  · change normalToOriginal R (originalToNormal R (normalSecondCoord R)) =
      normalSecondCoord R
    rw [originalToNormal_d, normalToOriginal_d]

/-- The genuine `R`-algebra isomorphism from the independent normalized presentation. -/
def normalCoordinateAlgebraEquiv : NormalCoordinateRing R ≃ₐ[R] CoordinateRing R :=
  { normalToOriginal R with
    invFun := originalToNormal R
    left_inv := DFunLike.congr_fun (originalToNormal_comp_normalToOriginal R)
    right_inv := DFunLike.congr_fun (normalToOriginal_comp_originalToNormal R) }

@[simp] theorem normalCoordinateAlgebraEquiv_apply (x : NormalCoordinateRing R) :
    normalCoordinateAlgebraEquiv R x = normalToOriginal R x := rfl

@[simp] theorem normalCoordinateAlgebraEquiv_symm_apply (x : CoordinateRing R) :
    (normalCoordinateAlgebraEquiv R).symm x = originalToNormal R x := rfl

/-- The independent normal Weierstrass equation, with marked coordinates `(0,0)` and `(D,D)`. -/
def normalPresentedCurve : WeierstrassCurve (NormalCoordinateRing R) :=
  ⟨normalACoord R, 0, normalBCoord R, 0, 0⟩

theorem normalPresentedCurve_delta :
    (normalPresentedCurve R).Δ =
      normalBCoord R ^ 3 * (normalACoord R ^ 3 - 27 * normalBCoord R) := by
  simp only [normalPresentedCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem normalPresentedCurve_isElliptic : (normalPresentedCurve R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, normalPresentedCurve_delta]
  exact ((normalBCoord_isUnit R).pow 3).mul (normalSmoothFactor_isUnit R)

theorem normalPresentedCurve_firstPoint : (normalPresentedCurve R).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero]
  rfl

theorem normalPresentedCurve_secondPoint :
    (normalPresentedCurve R).toAffine.Equation (normalDCoord R) (normalDCoord R) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [normalPresentedCurve, zero_mul, add_zero]
  have h := (normalUniversalParameters_equations R).1
  linear_combination h

/-- The forward comparison preserves the full normalized curve, coefficient by coefficient. -/
theorem normalToOriginal_curve :
    (normalPresentedCurve R).map (normalToOriginal R).toRingHom = normalCurve R := by
  ext <;> simp only [WeierstrassCurve.map, normalPresentedCurve,
    normalCurve_a₂, normalCurve_a₄, normalCurve_a₆, map_zero]
  · exact normalToOriginal_a R
  · exact normalToOriginal_b R

/-- The inverse comparison preserves the same marked normalized equation. -/
theorem originalToNormal_curve :
    (normalCurve R).map (originalToNormal R).toRingHom = normalPresentedCurve R := by
  ext <;> simp only [WeierstrassCurve.map, normalPresentedCurve,
    normalCurve_a₂, normalCurve_a₄, normalCurve_a₆, map_zero]
  · exact originalToNormal_a1 R
  · exact originalToNormal_a3 R

/-- The explicit isomorphism carries the independent curve and second marked coordinate
to the already constructed normalized family and its actual marked coordinate. -/
theorem normalCoordinateAlgebraEquiv_marked :
    (normalPresentedCurve R).map (normalCoordinateAlgebraEquiv R).toRingHom =
        normalCurve R ∧
      normalCoordinateAlgebraEquiv R (normalDCoord R) = normalSecondCoord R :=
  ⟨normalToOriginal_curve R, normalToOriginal_d R⟩

section Evaluation

variable {T : Type*} [CommRing T] [Algebra R T]

/-- Both classifying maps agree under the concrete algebra isomorphism. -/
theorem normalAlgebraEval_comparison (p : Parameters T) :
    normalAlgebraEval R p = (normalParameterEval R p).comp (normalToOriginal R) := by
  apply normalAlgebraHom_ext R <;> simp

theorem normalParameterEval_comparison (p : Parameters T) :
    normalParameterEval R p = (normalAlgebraEval R p).comp (originalToNormal R) := by
  apply (normalParameterEquiv R).injective
  apply Parameters.ext
  · change normalParameterEval R p (normalCurve R).a₁ =
      normalAlgebraEval R p (originalToNormal R (normalCurve R).a₁)
    rw [normalParameterEval_a1, originalToNormal_a1, normalAlgebraEval_aCoord]
  · change normalParameterEval R p (normalCurve R).a₃ =
      normalAlgebraEval R p (originalToNormal R (normalCurve R).a₃)
    rw [normalParameterEval_a3, originalToNormal_a3, normalAlgebraEval_bCoord]
  · change normalParameterEval R p (normalSecondCoord R) =
      normalAlgebraEval R p (originalToNormal R (normalSecondCoord R))
    rw [normalParameterEval_d, originalToNormal_d, normalAlgebraEval_dCoord]

end Evaluation
end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalCoordinateAlgebraEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalCoordinateAlgebraEquiv_marked
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalAlgebraEval_comparison
