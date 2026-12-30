import RequestProject.Bridge.TauCetiReductionAutomorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point

/-!
# Reduction of a Frobenius-lifting automorphism is relative Frobenius (CM-4e (a))

Let `σ` be a valuation-preserving automorphism of a valued field `F` whose induced automorphism
`σ̄` of the residue field is `x ↦ x ^ p`. For a curve `W` integral at the valuation, the
reduction of `σ P ∈ (σW)(F)` is the image of the reduction of `P` under the relative Frobenius
isogeny `W̃ → W̃⁽ᵖ⁾`, where `(σW)~ = W̃⁽ᵖ⁾`.
-/

set_option backward.isDefEq.respectTransparency true

open WeierstrassCurve IsLocalRing WeierstrassCurve.Affine TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.FrobeniusReduction

section RelFrob

variable {k : Type*} [Field k] (p : ℕ) [ExpChar k p] (W : WeierstrassCurve.Affine k)

/-- **Relative Frobenius acts on points by raising coordinates to the `p`-th power.** -/
theorem pointMap_relativeFrobeniusIsogeny [DecidableEq k] [W.IsElliptic] (P : W.Point) :
    (Hom.ofIsogeny (relativeFrobeniusIsogeny p W)).pointMap P =
      Point.mapAlong (frobenius k p) (frobenius k p).injective P := by
  rcases P with _ | ⟨a, b, h⟩
  · exact (Hom.pointMap_zero _).trans (Point.mapAlong_zero _ _).symm
  have := expChar_of_injective_algebraMap (algebraMap k W.FunctionField).injective p
  rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    Point.mapAlong_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some,
    xCoord_tautologicalPoint_relativeFrobeniusIsogeny,
    yCoord_tautologicalPoint_relativeFrobeniusIsogeny, frobenius_def,
    frobenius_def, map_pow, map_pow, ← sub_pow_expChar, ← sub_pow_expChar,
    map_pow, map_pow]
  have hr : p ≠ 0 := expChar_ne_zero k p
  exact ⟨pow_lt_one₀ zero_le (valuation_pointPlace_genericX_sub_lt_one W h.1) hr,
    pow_lt_one₀ zero_le (valuation_pointPlace_genericY_sub_lt_one W h.1) hr⟩

end RelFrob

theorem cast_trans {k : Type*} [Field k] [DecidableEq k] {E₁ E₂ E₃ : WeierstrassCurve k} (h₁ : E₁ = E₂)
    (h₂ : E₂ = E₃) (x : E₁.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) (h₁.trans h₂) x =
      AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₂
        (AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point) h₁ x) := by
  subst h₁; subst h₂; rfl

theorem cast_mapAlong {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)
    {f g : k →+* k} (h : f = g) (Q : E.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve k ↦ E.toAffine.Point)
        (congrArg (fun f ↦ E.map f) h) (Q.mapAlong f f.injective) = Q.mapAlong g g.injective := by
  subst h; rfl

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  (σ : F ≃+* F) (hσ : ∀ x, v (σ x) = v x) (W : WeierstrassCurve F)
  [IsIntegral v.valuationSubring W] [IsIntegral v.valuationSubring (W.map (σ : F →+* F))]
  [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)]
  [(integralModel v.valuationSubring W).IsElliptic]
  [(integralModel v.valuationSubring (W.map (σ : F →+* F))).IsElliptic]
  (p : ℕ) [ExpChar (ResidueField v.valuationSubring) p]

/-- `σ̄` is the `p`-power Frobenius. -/
theorem σbar_eq_frobenius (hfrob : ∀ x, ReductionAut.σbar v σ hσ x = x ^ p) :
    ReductionAut.σbar v σ hσ = frobenius (ResidueField v.valuationSubring) p :=
  RingHom.ext fun x ↦ (hfrob x).trans (frobenius_def p x).symm

/-- The reduction of `σW` is the Frobenius twist of the reduction of `W`. -/
theorem reduction_map_eq_frobenius (hfrob : ∀ x, ReductionAut.σbar v σ hσ x = x ^ p) :
    (integralModel v.valuationSubring (W.map (σ : F →+* F))).map (residue v.valuationSubring) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).map
        (frobenius (ResidueField v.valuationSubring) p) :=
  (ReductionAut.reduction_map v σ hσ W).trans
    (congrArg (fun f ↦ ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).map f)
      (σbar_eq_frobenius v σ hσ p hfrob))

/-- **CM-4e (a).** If `σ` lifts the `p`-power Frobenius, the reduction of `σ P` is the relative
Frobenius of the reduction of `P`. -/
theorem reductionHom_mapAlong_eq_relativeFrobenius
    (hfrob : ∀ x, ReductionAut.σbar v σ hσ x = x ^ p) (P : W.toAffine.Point) :
    AddEquiv.cast (M := fun E : WeierstrassCurve (ResidueField v.valuationSubring) ↦
        E.toAffine.Point) (reduction_map_eq_frobenius v σ hσ W p hfrob)
      (WeierstrassCurve.Affine.Point.reductionHom v (P.mapAlong (σ : F →+* F) (σ : F →+* F).injective)) =
    (Hom.ofIsogeny (relativeFrobeniusIsogeny p
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine)).pointMap
        (WeierstrassCurve.Affine.Point.reductionHom v P) := by
  rw [pointMap_relativeFrobeniusIsogeny]
  refine (cast_trans (ReductionAut.reduction_map v σ hσ W) (congrArg
    (fun f ↦ ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).map f)
      (σbar_eq_frobenius v σ hσ p hfrob)) _).trans ?_
  rw [ReductionAut.reductionHom_mapAlong]
  exact cast_mapAlong _ (σbar_eq_frobenius v σ hσ p hfrob) _

end VasiuICM.TauCetiBridge.FrobeniusReduction
