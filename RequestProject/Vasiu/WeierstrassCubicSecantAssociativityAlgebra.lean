import RequestProject.Vasiu.WeierstrassCubicSecant

/-! # Secant associativity over arbitrary commutative rings

The slope identities use units only for actual coordinate differences.
No division by two or three, reducedness, or field hypothesis is used.
This is the algebraic identity to be applied on the actual generic triple open.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u

private theorem secant_slope_relations {R : Type u} [CommRing R]
    (a l m t u H D E α β : R)
    (hDE : E-D = (m-l)*(l+m+a))
    (hC : H*(l-m)+D*α-E*β = 0)
    (hT : t*D+H+(l+a)*D+(l+m+a)*β = 0)
    (hU : u*E+H+(m+a)*E+(l+m+a)*α = 0)
    (hD : IsUnit D) (hE : IsUnit E) :
    t+l = u+m ∧ (m-l)*(t+l+a) = β-α := by
  have hTU : D*E*(t+l-u-m) = 0 := by
    linear_combination E*hT-D*hU-H*hDE+(l+m+a)*hC
  have hT' : D*((m-l)*(t+l+a)-(β-α)) = 0 := by
    linear_combination (m-l)*hT+hC+β*hDE
  constructor
  · have hz : t+l-u-m = 0 :=
      (hD.mul hE).isRegular.left (by simpa only [mul_zero] using! hTU)
    linear_combination hz
  · exact sub_eq_zero.mp (hD.isRegular.left (by simpa only [mul_zero] using! hT'))

/-- Associativity of the two secant expressions when all four required
coordinate differences are units. This is an identity over any commutative ring. -/
theorem secant_associativity_of_unit_differences {R : Type u} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ x₃ y₁ y₂ y₃ l m t u : R)
    (h₁ : V.toAffine.Equation x₁ y₁)
    (h₂ : V.toAffine.Equation x₂ y₂)
    (h₃ : V.toAffine.Equation x₃ y₃)
    (hl : l*(x₁-x₂) = y₁-y₂)
    (hm : m*(x₃-x₂) = y₃-y₂)
    (ht : t*(V.toAffine.addX x₁ x₂ l-x₃) = V.toAffine.addY x₁ x₂ y₁ l-y₃)
    (hu : u*(V.toAffine.addX x₂ x₃ m-x₁) = V.toAffine.addY x₂ x₃ y₂ m-y₁)
    (h₁₂ : IsUnit (x₁-x₂)) (h₃₂ : IsUnit (x₃-x₂))
    (hD : IsUnit (V.toAffine.addX x₁ x₂ l-x₃))
    (hE : IsUnit (V.toAffine.addX x₂ x₃ m-x₁)) :
    V.toAffine.addX (V.toAffine.addX x₁ x₂ l) x₃ t =
        V.toAffine.addX x₁ (V.toAffine.addX x₂ x₃ m) u ∧
      V.toAffine.addY (V.toAffine.addX x₁ x₂ l) x₃
        (V.toAffine.addY x₁ x₂ y₁ l) t =
        V.toAffine.addY x₁ (V.toAffine.addX x₂ x₃ m) y₁ u := by
  let H := 2*y₂+V.a₁*x₂+V.a₃
  let D := V.toAffine.addX x₁ x₂ l-x₃
  let E := V.toAffine.addX x₂ x₃ m-x₁
  have hy₁ : y₁ = y₂+l*(x₁-x₂) := by linear_combination -hl
  have hy₃ : y₃ = y₂+m*(x₃-x₂) := by linear_combination -hm
  have he₁ := (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp h₁
  have he₂ := (WeierstrassCurve.Affine.equation_iff' x₂ y₂).mp h₂
  have he₃ := (WeierstrassCurve.Affine.equation_iff' x₃ y₃).mp h₃
  rw [hy₁] at he₁
  rw [hy₃] at he₃
  have hc₁₂ : H*l+(l^2+V.a₁*l)*(x₁-x₂)+V.a₁*y₂-
      (x₁^2+x₁*x₂+x₂^2+V.a₂*(x₁+x₂)+V.a₄) = 0 := by
    apply h₁₂.isRegular.left
    simp only [mul_zero]
    dsimp only [H]
    linear_combination he₁-he₂
  have hc₃₂ : H*m+(m^2+V.a₁*m)*(x₃-x₂)+V.a₁*y₂-
      (x₃^2+x₃*x₂+x₂^2+V.a₂*(x₃+x₂)+V.a₄) = 0 := by
    apply h₃₂.isRegular.left
    simp only [mul_zero]
    dsimp only [H]
    linear_combination he₃-he₂
  have hC : H*(l-m)+D*(x₁-x₂)-E*(x₃-x₂) = 0 := by
    dsimp only [D, E, WeierstrassCurve.Affine.addX]
    linear_combination hc₁₂-hc₃₂
  have hDE : E-D = (m-l)*(l+m+V.a₁) := by
    dsimp only [D, E, WeierstrassCurve.Affine.addX]
    ring
  have hT : t*D+H+(l+V.a₁)*D+(l+m+V.a₁)*(x₃-x₂) = 0 := by
    dsimp only [D, H]
    rw [hy₁, hy₃] at ht
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] at ht ⊢
    linear_combination ht
  have hU : u*E+H+(m+V.a₁)*E+(l+m+V.a₁)*(x₁-x₂) = 0 := by
    dsimp only [E, H]
    rw [hy₁] at hu
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] at hu ⊢
    linear_combination hu
  obtain ⟨htu, hcross⟩ := secant_slope_relations V.a₁ l m t u H D E
    (x₁-x₂) (x₃-x₂) hDE hC hT hU hD hE
  have hx : V.toAffine.addX (V.toAffine.addX x₁ x₂ l) x₃ t =
      V.toAffine.addX x₁ (V.toAffine.addX x₂ x₃ m) u := by
    simp only [WeierstrassCurve.Affine.addX]
    linear_combination (t+u+V.a₁+l-m)*htu+2*hcross
  refine ⟨hx, ?_⟩
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY]
  rw [← hx]
  simp only [WeierstrassCurve.Affine.addX] at hx ⊢
  simp only [hy₁, hy₃] at ht ⊢
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] at ht
  linear_combination -(t^2+V.a₁*t-l^2-V.a₁*l+x₁+x₂-x₃-x₁)*htu -
    (t-l)*hcross + ht

/-- The cyclic form compares the two actual iterated secant outputs directly. -/
theorem secant_associativity_cyclic_of_unit_differences {R : Type u} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ x₃ y₁ y₂ y₃ l m t u : R)
    (h₁ : V.toAffine.Equation x₁ y₁)
    (h₂ : V.toAffine.Equation x₂ y₂)
    (h₃ : V.toAffine.Equation x₃ y₃)
    (hl : l*(x₁-x₂) = y₁-y₂)
    (hm : m*(x₃-x₂) = y₃-y₂)
    (ht : t*(V.toAffine.addX x₁ x₂ l-x₃) = V.toAffine.addY x₁ x₂ y₁ l-y₃)
    (hu : u*(V.toAffine.addX x₂ x₃ m-x₁) = V.toAffine.addY x₂ x₃ y₂ m-y₁)
    (h₁₂ : IsUnit (x₁-x₂)) (h₃₂ : IsUnit (x₃-x₂))
    (hD : IsUnit (V.toAffine.addX x₁ x₂ l-x₃))
    (hE : IsUnit (V.toAffine.addX x₂ x₃ m-x₁)) :
    V.toAffine.addX (V.toAffine.addX x₁ x₂ l) x₃ t =
        V.toAffine.addX (V.toAffine.addX x₂ x₃ m) x₁ u ∧
      V.toAffine.addY (V.toAffine.addX x₁ x₂ l) x₃
        (V.toAffine.addY x₁ x₂ y₁ l) t =
        V.toAffine.addY (V.toAffine.addX x₂ x₃ m) x₁
          (V.toAffine.addY x₂ x₃ y₂ m) u := by
  obtain ⟨hx, hy⟩ := secant_associativity_of_unit_differences V x₁ x₂ x₃ y₁ y₂ y₃
    l m t u h₁ h₂ h₃ hl hm ht hu h₁₂ h₃₂ hD hE
  constructor
  · exact hx.trans (by simp only [WeierstrassCurve.Affine.addX]; ring)
  · refine hy.trans ?_
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX] at hu ⊢
    linear_combination -hu

end VasiuICM.WeierstrassCubic
