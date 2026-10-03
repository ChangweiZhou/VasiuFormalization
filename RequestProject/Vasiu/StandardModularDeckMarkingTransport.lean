import RequestProject.Vasiu.StandardModularDeckLift
import RequestProject.Vasiu.StandardModularAdelicPeriodSwap

/-!
# Transporting the actual legacy deck marking to the swapped marking

The existing deck matrix D is retained. The integer matrix T=[[1,0],[1,1]]
conjugates it to S. Right translation by the actual integral adelic T inverse
is constructed as an equivalence of the principal-three double quotient.
It intertwines actual right translation by the existing deckCoverPoint with
the checked swap translation. The transported classifier therefore satisfies
the coordinate-involution law without an assumed action equality.

This is an actual change of marking on adelic representatives and their
principal-level quotient. It does not identify D with S, construct the
ambient enlarged-level carrier, or assert a canonical scheme isomorphism.
-/

noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization

open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
open StandardModularDeckLift

/-- The actual integral change of basis conjugating the legacy marking. -/
def markingChangeInt : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by decide
  inv_val := by decide

theorem markingChangeInt_conjugate_deck :
    markingChangeInt * deckIntGL * markingChangeInt⁻¹ = integerSwapMatrix := by
  decide

def markingChangeMatrix : GeneralLinearTwoFiniteAdeleMatrixGroup :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) markingChangeInt

theorem markingChangeMatrix_integral : generalLinearTwoMatrixIntegral markingChangeMatrix := by
  constructor
  · intro i j
    change ((markingChangeInt.val i j : ℤ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet
    exact StandardModularDeckLift.intCast_mem_integralSet _
  · intro i j
    change ((markingChangeInt.inv i j : ℤ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet
    exact StandardModularDeckLift.intCast_mem_integralSet _

/-- Actual conjugacy after embedding the exact existing D into finite adeles. -/
theorem markingChangeMatrix_conjugate_deck :
    markingChangeMatrix * deckMatrix * markingChangeMatrix⁻¹ = adelicSwapLift.val := by
  rw [adelicSwapLift_eq_integer, markingChangeMatrix, deckMatrix,
    ← map_inv, ← map_mul, ← map_mul, markingChangeInt_conjugate_deck]

theorem deckMatrix_mul_markingChangeMatrix_inv :
    deckMatrix * markingChangeMatrix⁻¹ = markingChangeMatrix⁻¹ * adelicSwapLift.val := by
  calc
    _ = markingChangeMatrix⁻¹ *
        (markingChangeMatrix * deckMatrix * markingChangeMatrix⁻¹) := by group
    _ = _ := by rw [markingChangeMatrix_conjugate_deck]

/-- The classifier with the explicitly transported marking. -/
def reMarkedAdelicPeriodClassifyingMap (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    CoordinateRing →ₐ[ℚ] ℂ :=
  adelicPeriodClassifyingMap J (g * markingChangeMatrix⁻¹)

theorem reMarkedAdelicPeriodClassifyingMap_deck (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) :
    reMarkedAdelicPeriodClassifyingMap J (g * deckMatrix) =
      (reMarkedAdelicPeriodClassifyingMap J g).comp sigmaAlg := by
  unfold reMarkedAdelicPeriodClassifyingMap
  rw [mul_assoc, deckMatrix_mul_markingChangeMatrix_inv, ← mul_assoc]
  exact adelicPeriodClassifyingMap_swap J _

/-- T as an actual integral point of the represented group. -/
def markingChangePoint : generalLinearTwoFiniteAdeleIntegralLevel :=
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  ⟨e.symm markingChangeMatrix, by
    change e (e.symm markingChangeMatrix) ∈ generalLinearTwoMatrixIntegralSubgroup
    rw [e.apply_symm_apply]
    exact markingChangeMatrix_integral⟩

theorem markingChangePoint_matrix :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      markingChangePoint.val = markingChangeMatrix :=
  MulEquiv.apply_symm_apply _ _

private theorem principalThree_conjugate_integral
    (t : generalLinearTwoFiniteAdeleIntegralLevel) (u : FiniteAdelicGL2)
    (hu : u ∈ generalLinearTwoFiniteAdelePrincipalLevel 3) :
    t.val⁻¹ * u * t.val ∈ generalLinearTwoFiniteAdelePrincipalLevel 3 := by
  let v : generalLinearTwoFiniteAdeleIntegralLevel := ⟨u, hu.1⟩
  have hv : v ∈ integralPointModThree.ker := by
    rw [integralPointModThree_ker]
    exact hu
  have hc : t⁻¹ * v * t ∈ integralPointModThree.ker := by
    change integralPointModThree (t⁻¹ * v * t) = 1
    have hv' : integralPointModThree v = 1 := hv
    simp only [map_mul, map_inv, hv', mul_one, inv_mul_cancel]
  rw [integralPointModThree_ker] at hc
  exact hc

private def integralRightTranslate (t : generalLinearTwoFiniteAdeleIntegralLevel) :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) →
      ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) :=
  Quotient.map (fun x => (x.1, x.2 * t.val)) (by
    intro x y h
    obtain ⟨q,u,hJ,hg⟩ := h
    refine ⟨q, ⟨t.val⁻¹ * u.val * t.val,
      principalThree_conjugate_integral t u.val u.property⟩, hJ, ?_⟩
    change y.2 * t.val = rationalToFiniteAdeles q * (x.2 * t.val) *
      (t.val⁻¹ * u.val * t.val)
    rw [hg]
    group)

private def integralRightEquiv (t : generalLinearTwoFiniteAdeleIntegralLevel) :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) ≃
      ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) where
  toFun := integralRightTranslate t
  invFun := integralRightTranslate t⁻¹
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (x.1, (x.2 * t.val) * t.val⁻¹) = Quotient.mk _ x
      exact congrArg (Quotient.mk _) (Prod.ext rfl (by group))
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (x.1, (x.2 * t.val⁻¹) * t.val) = Quotient.mk _ x
      exact congrArg (Quotient.mk _) (Prod.ext rfl (by group))

/-- The actual marking transport is right T inverse; its constructed inverse
is right T. Both maps preserve the actual principal level. -/
def markingChangePrincipalEquiv :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) ≃
      ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) :=
  integralRightEquiv markingChangePoint⁻¹

theorem markingChangePrincipalEquiv_mk (x : ComplexUniformizationPairs) :
    markingChangePrincipalEquiv
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3)) x) =
      Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3))
        (x.1, x.2 * markingChangePoint.val⁻¹) := rfl

/-- Actual translation by the existing D point at principal level three. -/
def principalThreeDeckRightTranslate :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) →
      ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) :=
  integralRightTranslate ⟨deckCoverPoint, deckCoverPoint_mem_integral⟩

/-- The actual marking equivalence intertwines the prescribed D translation
with the checked S translation on the actual quotient. -/
theorem markingChangePrincipalEquiv_deck
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    markingChangePrincipalEquiv (principalThreeDeckRightTranslate x) =
      principalThreePeriodSwap (markingChangePrincipalEquiv x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk _ (x.1, (x.2 * deckCoverPoint) * markingChangePoint.val⁻¹) =
      Quotient.mk _ (x.1, (x.2 * markingChangePoint.val⁻¹) * adelicSwapPoint.val)
    apply congrArg (Quotient.mk _)
    apply Prod.ext
    · rfl
    · apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
      simp only [map_mul, map_inv, markingChangePoint_matrix, adelicSwapPoint_matrix,
        deckCoverPoint, MulEquiv.apply_symm_apply]
      rw [mul_assoc, deckMatrix_mul_markingChangeMatrix_inv, ← mul_assoc]

/-- The principal-level classifier with the proved actual marking transport. -/
def reMarkedPrincipalThreeClassifyingMap
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    CoordinateRing →ₐ[ℚ] ℂ :=
  principalThreePeriodClassifyingMap (markingChangePrincipalEquiv x)

theorem reMarkedPrincipalThreeClassifyingMap_deck
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    reMarkedPrincipalThreeClassifyingMap (principalThreeDeckRightTranslate x) =
      (reMarkedPrincipalThreeClassifyingMap x).comp sigmaAlg := by
  unfold reMarkedPrincipalThreeClassifyingMap
  rw [markingChangePrincipalEquiv_deck, principalThreePeriodClassifyingMap_swap]

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.markingChangeMatrix_conjugate_deck
#print axioms VasiuICM.StandardModularPeriodUniformization.reMarkedAdelicPeriodClassifyingMap_deck
#print axioms VasiuICM.StandardModularPeriodUniformization.markingChangePrincipalEquiv
#print axioms VasiuICM.StandardModularPeriodUniformization.markingChangePrincipalEquiv_deck
#print axioms VasiuICM.StandardModularPeriodUniformization.reMarkedPrincipalThreeClassifyingMap_deck
