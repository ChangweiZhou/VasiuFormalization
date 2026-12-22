import RequestProject.Vasiu.StandardModularFineLevelThreeScheme
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Algebraic uniqueness of the marked level-three classifier

The existing field-valued fibre, coordinate-transform, parameter-rigidity,
and classifier-uniqueness declarations are isolated from the period and
finite-group-scheme constructions. Their names, statements, and proof bodies
are preserved. This is the algebraic prerequisite for identifying the explicit
deck involution with the swap of the actual marked generators.

No period comparison, moduli representability, or canonical-model statement
is asserted here.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

-- Preserve the proof budgets of the source rigidity module.
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

instance universalCurve_isElliptic_inst : universalCurve.IsElliptic :=
  universalCurve_isElliptic

section Fibre
variable {K : Type*} [Field K] (phi : CoordinateRing →+* K)

/-- The fibre of the universal level-three Weierstrass curve at a field-valued
point `phi` of the fine-level coordinate ring. -/
def fibreCurve : WeierstrassCurve K := universalCurve.map phi

instance fibreCurve_isElliptic : (fibreCurve phi).IsElliptic := by
  unfold fibreCurve; infer_instance

@[simp] theorem fibreCurve_a₁ : (fibreCurve phi).a₁ = phi a1 := rfl

@[simp] theorem fibreCurve_a₂ : (fibreCurve phi).a₂ = 0 := by
  simp [fibreCurve, universalCurve]

@[simp] theorem fibreCurve_a₃ : (fibreCurve phi).a₃ = phi a3 := rfl

@[simp] theorem fibreCurve_a₄ : (fibreCurve phi).a₄ = 0 := by
  simp [fibreCurve, universalCurve]

@[simp] theorem fibreCurve_a₆ : (fibreCurve phi).a₆ = 0 := by
  simp [fibreCurve, universalCurve]

theorem fibre_a3_ne_zero : phi a3 ≠ 0 := (a3_isUnit.map phi).ne_zero

theorem fibre_c_ne_zero : phi c ≠ 0 := (c_isUnit.map phi).ne_zero

end Fibre

section Parameters
variable {K : Type*} [Field K] [CharZero K] (beta gamma : K)

/-- The value of `a₃` at a parameter pair. -/
def paramA3 : K := -3 * gamma ^ 2 - beta - 3 * beta * gamma

/-- The value of the smoothness factor `a₁³ - 27a₃` at a parameter pair. -/
def paramSmoothFactor : K :=
  (3 * gamma - 1) ^ 3 - 27 * paramA3 beta gamma

end Parameters

section Transforms
variable {K : Type*} [Field K]

/-- The `X`-coordinate of the image of `(x, y)` under the admissible linear
change of variables `V`, i.e. under `(X, Y) ↦ ((X - r)/u², ⋯)`. -/
def variableChangeX (V : VariableChange K) (x : K) : K :=
  ((V.u⁻¹ : Kˣ) : K) ^ 2 * (x - V.r)

/-- The `Y`-coordinate of the image of `(x, y)` under the admissible linear
change of variables `V`, i.e. under `(X, Y) ↦ (⋯, (Y - s(X - r) - t)/u³)`. -/
def variableChangeY (V : VariableChange K) (x y : K) : K :=
  ((V.u⁻¹ : Kˣ) : K) ^ 3 * (y - V.s * (x - V.r) - V.t)

@[simp] theorem variableChangeX_one (x : K) :
    variableChangeX (1 : VariableChange K) x = x := by
  simp [variableChangeX, VariableChange.one_def]

@[simp] theorem variableChangeY_one (x y : K) :
    variableChangeY (1 : VariableChange K) x y = y := by
  simp [variableChangeY, VariableChange.one_def]

theorem variableChangeX_mul (V V' : VariableChange K) (x : K) :
    variableChangeX (V * V') x = variableChangeX V (variableChangeX V' x) := by
  have hu : ((V.u : Kˣ) : K) ≠ 0 := V.u.ne_zero
  have hu' : ((V'.u : Kˣ) : K) ≠ 0 := V'.u.ne_zero
  simp only [variableChangeX, VariableChange.mul_def, mul_inv, Units.val_mul,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem variableChangeY_mul (V V' : VariableChange K) (x y : K) :
    variableChangeY (V * V') x y
      = variableChangeY V (variableChangeX V' x) (variableChangeY V' x y) := by
  have hu : ((V.u : Kˣ) : K) ≠ 0 := V.u.ne_zero
  have hu' : ((V'.u : Kˣ) : K) ≠ 0 := V'.u.ne_zero
  simp only [variableChangeX, variableChangeY, VariableChange.mul_def, mul_inv,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem variableChangeX_inv (V : VariableChange K) (x : K) :
    variableChangeX V⁻¹ (variableChangeX V x) = x := by
  rw [← variableChangeX_mul, inv_mul_cancel, variableChangeX_one]

theorem variableChangeY_inv (V : VariableChange K) (x y : K) :
    variableChangeY V⁻¹ (variableChangeX V x) (variableChangeY V x y) = y := by
  rw [← variableChangeY_mul, inv_mul_cancel, variableChangeY_one]

/-- A Weierstrass curve in *Deuring normal form* `Y² + a₁XY + a₃Y = X³`.  The
affine origin `(0,0)` is a point of order three on it as soon as `a₃ ≠ 0`. -/
def deuringCurve (a1 a3 : K) : WeierstrassCurve K := ⟨a1, 0, a3, 0, 0⟩

end Transforms

section Rigidity
variable {K : Type*} [Field K] [CharZero K]

/-- The Weierstrass curve attached to a parameter pair, i.e. the fibre of the
universal fine-level family. -/
def paramCurve (beta gamma : K) : WeierstrassCurve K :=
  deuringCurve (3 * gamma - 1) (paramA3 beta gamma)

/-- An admissible parameter pair: a point of the fine-level scheme with values
in `K`. -/
structure IsAdmissibleParam (beta gamma : K) : Prop where
  /-- the defining relation of the affine level-three quotient -/
  rel : beta ^ 3 = (beta + gamma) ^ 3
  /-- `C` is inverted -/
  gamma_ne : gamma ≠ 0
  /-- `a₃` is inverted -/
  a3_ne : paramA3 beta gamma ≠ 0
  /-- the smoothness factor `a₁³ - 27a₃` is inverted -/
  smooth_ne : paramSmoothFactor beta gamma ≠ 0

/-- **Rigidity.**  An admissible linear change of variables between the curves
of two admissible parameter pairs which fixes the first marked point `(0,0)` and
matches the second marked points is the identity, and the two parameter pairs
coincide. -/
theorem param_rigidity {beta gamma beta' gamma' : K}
    (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hgamma : gamma ≠ 0)
    (ha3 : paramA3 beta gamma ≠ 0)
    (hsf : paramSmoothFactor beta gamma ≠ 0)
    (V : VariableChange K)
    (hcurve : V • paramCurve beta gamma = paramCurve beta' gamma')
    (hfirstX : variableChangeX V 0 = 0) (hfirstY : variableChangeY V 0 0 = 0)
    (hsecondX : variableChangeX V gamma = gamma')
    (hsecondY : variableChangeY V gamma (beta + gamma) = beta' + gamma') :
    V = 1 ∧ beta' = beta ∧ gamma' = gamma := by
  set v : K := ((V.u⁻¹ : Kˣ) : K) with hvdef
  have hv0 : v ≠ 0 := (V.u⁻¹).ne_zero
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv0
  have hA : 3 * beta ^ 2 + 3 * beta * gamma + gamma ^ 2 = 0 := by
    have h : gamma * (3 * beta ^ 2 + 3 * beta * gamma + gamma ^ 2) = 0 := by
      linear_combination -hrel
    exact (mul_eq_zero.mp h).resolve_left hgamma
  have hr : V.r = 0 := by
    simp only [variableChangeX, zero_sub, mul_eq_zero, neg_eq_zero] at hfirstX
    rcases hfirstX with h | h
    · exact absurd h (pow_ne_zero 2 hv0)
    · exact h
  have ht : V.t = 0 := by
    simp only [variableChangeY, hr, zero_sub, sub_self, mul_zero, mul_eq_zero,
      neg_eq_zero] at hfirstY
    rcases hfirstY with h | h
    · exact absurd h hv3
    · exact h
  have h1 := congrArg WeierstrassCurve.a₁ hcurve
  have h3 := congrArg WeierstrassCurve.a₃ hcurve
  have h4 := congrArg WeierstrassCurve.a₄ hcurve
  simp only [paramCurve, deuringCurve, variableChange_a₁, variableChange_a₃,
    variableChange_a₄, hr, ht, ← hvdef] at h1 h3 h4
  simp only [variableChangeX, variableChangeY, hr, ht, ← hvdef] at hsecondX hsecondY
  have hs : V.s = 0 := by
    have h : v ^ 4 * (V.s * paramA3 beta gamma) = 0 := by linear_combination -h4
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero 4 hv0)
    · exact (mul_eq_zero.mp h).resolve_right ha3
  rw [hs] at h1 hsecondY
  have hgamma' : gamma' = v ^ 2 * gamma := by linear_combination -hsecondX
  have hbeta' : beta' = v ^ 3 * (beta + gamma) - v ^ 2 * gamma := by
    linear_combination -hsecondY - hgamma'
  subst hgamma' hbeta'
  by_cases hv1 : v = 1
  · refine ⟨?_, by rw [hv1]; ring, by rw [hv1]; ring⟩
    have hu1 : (V.u⁻¹ : Kˣ) = 1 := Units.val_eq_one.mp hv1
    have hu : V.u = 1 := inv_eq_one.mp hu1
    ext <;> simp [VariableChange.one_def, hu, hr, hs, ht]
  · exfalso
    have hfac : (v - 1) * (3 * gamma * v + 1) = 0 := by linear_combination -h1
    have hv : 3 * gamma * v + 1 = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hv1
      · exact h
    have hkey : gamma * (v ^ 3 * ((v - 1) * (1 - 3 * beta * (v + 1)))) = 0 := by
      simp only [paramA3] at h3
      linear_combination (-1 : K) * h3 + gamma * (v ^ 4 - v ^ 2) * hv
    have hlin : 1 - 3 * beta * (v + 1) = 0 := by
      rcases mul_eq_zero.mp hkey with h | h
      · exact absurd h hgamma
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hv3
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h) hv1
      · exact h
    have hbg : gamma * (3 * beta - 1) = beta := by
      linear_combination (-gamma) * hlin + (-beta) * hv
    have hbeta0 : beta ≠ 0 := by
      intro h
      rw [h] at hbg
      exact hgamma (by linear_combination -hbg)
    have hQ : 27 * beta ^ 2 - 9 * beta + 1 = 0 := by
      have h : beta ^ 2 * (27 * beta ^ 2 - 9 * beta + 1) = 0 := by
        linear_combination (3 * beta - 1) ^ 2 * hA
          - (3 * beta * (3 * beta - 1) + gamma * (3 * beta - 1) + beta) * hbg
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hbeta0)
    have h3b : 3 * beta - 1 ≠ 0 := by
      intro h
      exact one_ne_zero (α := K) (by linear_combination hQ - 9 * beta * h)
    have hgam : gamma = -9 * beta ^ 2 := by
      have h : gamma * (3 * beta - 1) = (-9 * beta ^ 2) * (3 * beta - 1) := by
        linear_combination hbg + beta * hQ
      exact mul_right_cancel₀ h3b h
    apply hsf
    rw [hgam]
    simp only [paramSmoothFactor, paramA3]
    linear_combination (-729 * beta ^ 4 - 243 * beta ^ 3 + 108 * beta ^ 2
      + 18 * beta - 1) * hQ

/-- **Uniqueness of the parameter point.**  If two admissible linear changes of
variables carry the same marked curve `(W, (x₀,y₀), (x₁,y₁))` to the curves and
sections of two parameter pairs, and the first pair is admissible, then the two
parameter pairs coincide. -/
theorem param_eq_of_variableChange {W : WeierstrassCurve K} {x0 y0 x1 y1 : K}
    {beta gamma beta' gamma' : K} (h : IsAdmissibleParam beta gamma)
    {V V' : VariableChange K}
    (hV : V • W = paramCurve beta gamma)
    (hV0x : variableChangeX V x0 = 0) (hV0y : variableChangeY V x0 y0 = 0)
    (hV1x : variableChangeX V x1 = gamma)
    (hV1y : variableChangeY V x1 y1 = beta + gamma)
    (hV' : V' • W = paramCurve beta' gamma')
    (hV'0x : variableChangeX V' x0 = 0) (hV'0y : variableChangeY V' x0 y0 = 0)
    (hV'1x : variableChangeX V' x1 = gamma')
    (hV'1y : variableChangeY V' x1 y1 = beta' + gamma') :
    beta' = beta ∧ gamma' = gamma := by
  have hcomp : (V' * V⁻¹) • paramCurve beta gamma = paramCurve beta' gamma' := by
    rw [← hV, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    exact hV'
  have hX : ∀ t : K, variableChangeX (V' * V⁻¹) (variableChangeX V t)
      = variableChangeX V' t := by
    intro t
    rw [variableChangeX_mul, variableChangeX_inv]
  have hY : ∀ t s : K, variableChangeY (V' * V⁻¹) (variableChangeX V t)
      (variableChangeY V t s) = variableChangeY V' t s := by
    intro t s
    rw [variableChangeY_mul, variableChangeX_inv, variableChangeY_inv]
  have hfirstX : variableChangeX (V' * V⁻¹) 0 = 0 := by
    have h0 := hX x0
    rw [hV0x] at h0
    rw [h0, hV'0x]
  have hfirstY : variableChangeY (V' * V⁻¹) 0 0 = 0 := by
    have h0 := hY x0 y0
    rw [hV0x, hV0y] at h0
    rw [h0, hV'0y]
  have hsecondX : variableChangeX (V' * V⁻¹) gamma = gamma' := by
    have h0 := hX x1
    rw [hV1x] at h0
    rw [h0, hV'1x]
  have hsecondY : variableChangeY (V' * V⁻¹) gamma (beta + gamma)
      = beta' + gamma' := by
    have h0 := hY x1 y1
    rw [hV1x, hV1y] at h0
    rw [h0, hV'1y]
  obtain ⟨-, hb, hg⟩ := param_rigidity h.rel h.gamma_ne h.a3_ne h.smooth_ne
    (V' * V⁻¹) hcomp hfirstX hfirstY hsecondX hsecondY
  exact ⟨hb, hg⟩

end Rigidity

/-- A morphism out of the fixed fine-level-three coordinate ring is uniquely
determined by the images of its two universal level parameters.  The proof
uses, in order, the universal extensionality principles for the localization,
the defining quotient, and the two-variable polynomial ring. -/
theorem coordinateRing_ringHom_ext
    {R : Type*} [CommRing R]
    (f g : CoordinateRing →+* R)
    (hb : f b = g b) (hc : f c = g c) :
    f = g := by
  apply IsLocalization.ringHom_ext (M := Submonoid.powers denominatorBase)
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro q
    have hq :
        f.comp (algebraMap ℚ CoordinateRing) =
          g.comp (algebraMap ℚ CoordinateRing) :=
      Subsingleton.elim _ _
    simpa using! DFunLike.congr_fun hq q
  · intro i
    fin_cases i
    · simpa [b, bBase] using! hb
    · simpa [c, cBase] using! hc

end
end StandardModularFineLevelThreeScheme

namespace StandardModularPeriodUniformization
open StandardModularFineLevelThreeScheme WeierstrassCurve
noncomputable section

private theorem fibre_param (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    fibreCurve phi = paramCurve (phi b) (phi c) := by
  ext <;> simp [fibreCurve, universalCurve, paramCurve, deuringCurve,
    paramA3, a1_formula, a3_formula, map_ofNat]

private theorem fibre_admissible (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    IsAdmissibleParam (phi b) (phi c) := by
  have h3 : phi a3 = paramA3 (phi b) (phi c) := by
    simp [a3_formula, paramA3, map_ofNat]
  have hs : phi smoothFactor = paramSmoothFactor (phi b) (phi c) := by
    rw [← a1_cube_sub_27_a3]
    simp [a1_formula, h3, paramSmoothFactor, map_ofNat]
  refine ⟨?_, fibre_c_ne_zero (phi : CoordinateRing →+* ℂ), ?_, ?_⟩
  · simpa using! congrArg phi coordinate_relation
  · rw [← h3]
    exact fibre_a3_ne_zero (phi : CoordinateRing →+* ℂ)
  · rw [← hs]
    exact (smoothFactor_isUnit.map phi).ne_zero

theorem classifyingMap_unique (phi psi : CoordinateRing →ₐ[ℚ] ℂ)
    {W : WeierstrassCurve ℂ} {x0 y0 x1 y1 : ℂ} {V V' : VariableChange ℂ}
    (hV : V • W = fibreCurve phi)
    (h0x : variableChangeX V x0 = 0) (h0y : variableChangeY V x0 y0 = 0)
    (h1x : variableChangeX V x1 = phi c) (h1y : variableChangeY V x1 y1 = phi (b+c))
    (hV' : V' • W = fibreCurve psi)
    (h0x' : variableChangeX V' x0 = 0) (h0y' : variableChangeY V' x0 y0 = 0)
    (h1x' : variableChangeX V' x1 = psi c) (h1y' : variableChangeY V' x1 y1 = psi (b+c)) :
    phi = psi := by
  obtain ⟨hb,hc⟩ := param_eq_of_variableChange (fibre_admissible phi)
    (hV.trans (fibre_param phi)) h0x h0y h1x (by simpa using! h1y)
    (hV'.trans (fibre_param psi)) h0x' h0y' h1x' (by simpa using! h1y')
  have hh := coordinateRing_ringHom_ext (phi : CoordinateRing →+* ℂ)
    (psi : CoordinateRing →+* ℂ) hb.symm hc.symm
  exact AlgHom.ext fun t => DFunLike.congr_fun hh t

end
end StandardModularPeriodUniformization
end VasiuICM

#print axioms VasiuICM.StandardModularFineLevelThreeScheme.param_rigidity
#print axioms VasiuICM.StandardModularFineLevelThreeScheme.param_eq_of_variableChange
#print axioms VasiuICM.StandardModularPeriodUniformization.classifyingMap_unique
