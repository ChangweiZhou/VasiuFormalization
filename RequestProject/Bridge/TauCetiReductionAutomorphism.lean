import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel

/-!
# Reduction commutes with valuation-preserving field automorphisms (CM-4e(a))

Let `v` be a valuation on a field `F` and `σ` an automorphism of `F` with `v ∘ σ = v`. Then `σ`
restricts to the valuation ring `O` and induces an automorphism `σ̄` of the residue field. For a
Weierstrass curve `W` over `F` with an integral model, `W.map σ` has the integral model
`(integralModel O W).map σ`, its reduction is the reduction of `W` transported by `σ̄`, and the
reduction of `σ P` is `σ̄` of the reduction of `P`. When `σ̄` is the `p`-power Frobenius this is the
statement that the reduction of `σ P` is the image of the reduction of `P` under relative
Frobenius (CM-4e step (a) of the plan for `CMMainTheorem`).
-/


open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine.Point

namespace VasiuICM.TauCetiBridge.ReductionAut

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  (σ : F ≃+* F) (hσ : ∀ x, v (σ x) = v x)

include hσ in
theorem mem_iff (x : F) : σ x ∈ v.valuationSubring ↔ x ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff, hσ]

/-- The restriction of `σ` to the valuation ring. -/
def σO : v.valuationSubring ≃+* v.valuationSubring where
  toFun x := ⟨σ x, (mem_iff v σ hσ x).2 x.2⟩
  invFun x := ⟨σ.symm x, (mem_iff v σ hσ _).1 (by simpa using x.2)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] theorem coe_σO (x : v.valuationSubring) : (σO v σ hσ x : F) = σ x := rfl

/-- The automorphism of the residue field induced by `σ`. -/
noncomputable def σbar (v : Valuation F Γ₀) (σ : F ≃+* F) (hσ : ∀ x, v (σ x) = v x) :
    ResidueField v.valuationSubring →+* ResidueField v.valuationSubring :=
  (ResidueField.mapEquiv (σO v σ hσ)).toRingHom

theorem σbar_residue (x : v.valuationSubring) :
    σbar v σ hσ (residue _ x) = residue _ (σO v σ hσ x) :=
  ResidueField.map_residue _ x

variable (W : WeierstrassCurve F) [IsIntegral v.valuationSubring W]

theorem map_baseChange_integralModel :
    ((integralModel v.valuationSubring W).map (σO v σ hσ).toRingHom).baseChange F = W.map σ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  congr 1

include hσ in
theorem isIntegral_map : IsIntegral v.valuationSubring (W.map (σ : F →+* F)) :=
  ⟨(integralModel v.valuationSubring W).map (σO v σ hσ).toRingHom,
    (map_baseChange_integralModel v σ hσ W).symm⟩

variable [IsIntegral v.valuationSubring (W.map (σ : F →+* F))]

theorem integralModel_map :
    integralModel v.valuationSubring (W.map (σ : F →+* F)) =
      (integralModel v.valuationSubring W).map (σO v σ hσ).toRingHom :=
  integralModel_eq_of_baseChange_eq (map_baseChange_integralModel v σ hσ W)

/-- The reduction of `W.map σ` is the reduction of `W` transported along `σ̄`. -/
theorem reduction_map :
    (integralModel v.valuationSubring (W.map (σ : F →+* F))).map (residue v.valuationSubring) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).map
        (σbar v σ hσ) := by
  rw [integralModel_map v σ hσ, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1

theorem cast_some {k : Type*} [Field k] [DecidableEq k] {E₁ E₂ : WeierstrassCurve k} (h : E₁ = E₂) {x y : k}
    (hxy : E₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h (Affine.Point.some x y hxy) =
      Affine.Point.some x y (h ▸ hxy) := by
  subst h; rfl

variable [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)]
  [(integralModel v.valuationSubring W).IsElliptic]
  [(integralModel v.valuationSubring (W.map (σ : F →+* F))).IsElliptic]

/-- **Reduction commutes with `σ`**: the reduction of `σ P` is `σ̄` of the reduction of `P`. -/
theorem reductionHom_mapAlong (P : W.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve (ResidueField v.valuationSubring) ↦
        E.toAffine.Point) (reduction_map v σ hσ W)
      (reductionHom v (P.mapAlong (σ : F →+* F) (σ : F →+* F).injective)) =
    (reductionHom v P).mapAlong (σbar v σ hσ) (σbar v σ hσ).injective := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero, _root_.map_zero (reductionHom v),
      _root_.map_zero (reductionHom v), Affine.Point.mapAlong_zero, _root_.map_zero]
  · rw [Affine.Point.mapAlong_some]
    have hN : (W.map (σ : F →+* F)).toAffine.Nonsingular (σ x) (σ y) :=
      (Affine.map_nonsingular W.toAffine (σ : F →+* F).injective x y).mpr h
    by_cases hx : v x ≤ 1
    · have hσx : v (σ x) ≤ 1 := by rw [hσ]; exact hx
      have h1 := (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hN hσx).mp
        (by rw [WeierstrassCurve.Affine.nonsingularReduction_eq_top]; trivial)
      have h2 := (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v h hx).mp
        (by rw [WeierstrassCurve.Affine.nonsingularReduction_eq_top]; trivial)
      have e1 := reductionHom_some_of_valuation_le_one v hN hσx h1
      have e2 := reductionHom_some_of_valuation_le_one v h hx h2
      show AddEquiv.cast _ (reductionHom v (Affine.Point.some (σ x) (σ y) hN)) = _
      rw [e1, e2, cast_some, Affine.Point.mapAlong_some]
      rfl
    · have hσx : 1 < v (σ x) := by rw [hσ]; exact not_le.mp hx
      have e1 := reductionHom_some_of_one_lt v hN hσx
      have e2 := reductionHom_some_of_one_lt v h (not_le.mp hx)
      show AddEquiv.cast _ (reductionHom v (Affine.Point.some (σ x) (σ y) hN)) = _
      rw [e1, e2, _root_.map_zero, Affine.Point.mapAlong_zero]

end VasiuICM.TauCetiBridge.ReductionAut
