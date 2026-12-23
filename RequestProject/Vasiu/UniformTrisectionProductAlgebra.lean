import RequestProject.Vasiu.UniformTrisectionProductLevelData
import RequestProject.Vasiu.WeierstrassCubicTriplingFibreCoefficientPushout

/-! # The actual second extension is the product algebra of the two lift problems

The second marked polynomial is transported along L.S → L.T. Its canonical
root-preserving presentation equivalence and the already proved actual
fibre-to-trisection map identify its ring with the existing L.T2. The resulting
pushout keeps the original coefficient map and the original lifted X coordinate.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open CategoryTheory Limits WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


abbrev QFibreAlgebra := AffineMarkedFibreRing L.a1 L.a3 L.markedQx
abbrev QFibreAfterPAlgebra := AffineMarkedFibreRing
  (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) (algebraMap L.S L.T L.markedQx)

section Presentation

local instance qAfterP_fibreAlgebra : Algebra L.T L.qAfterP.PFibreAlgebra :=
  inferInstanceAs (Algebra L.qAfterP.S L.qAfterP.PFibreAlgebra)

local instance qAfterP_trisectionAlgebra : Algebra L.T L.qAfterP.T :=
  inferInstanceAs (Algebra L.qAfterP.S L.qAfterP.T)

/-- Existing second-step coordinates, viewed in the identical existing T2 ring. -/
def qLiftPx : L.T2 := L.qAfterP.liftPx
def qLiftPy : L.T2 := L.qAfterP.liftPy

/-- The only presentation change is the proved coefficient/scaling equality. -/
def qPresentationEquiv : L.QFibreAfterPAlgebra ≃ₐ[L.T] L.qAfterP.PFibreAlgebra :=
  AdjoinRoot.algEquivOfEq L.T _ _ (by
    change fibreXPolynomial (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3)
        (algebraMap L.S L.T L.markedQx) =
      fibreXPolynomial (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) L.qAfterP.markedPx
    rw [qAfterP_markedPx])

@[simp] theorem qPresentationEquiv_root :
    L.qPresentationEquiv (fibreRoot (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3)
      (algebraMap L.S L.T L.markedQx)) = fibreRoot L.qAfterP.a1 L.qAfterP.a3 L.qAfterP.markedPx :=
  AdjoinRoot.algEquivOfEq_root _ _ _

/-- The actual comparison with the existing second trisection algebra. -/
def qAfterPAlgebraEquiv : L.QFibreAfterPAlgebra ≃ₐ[L.T] L.T2 :=
  L.qPresentationEquiv.trans L.qAfterP.fibreToTrisectionEquiv

@[simp] theorem qAfterPAlgebraEquiv_root :
    L.qAfterPAlgebraEquiv (fibreRoot (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3)
      (algebraMap L.S L.T L.markedQx)) = L.qLiftPx := by
  unfold qLiftPx
  rw [qAfterPAlgebraEquiv, AlgEquiv.trans_apply, qPresentationEquiv_root]
  exact (L.qAfterP.fibreToTrisectionEquiv_apply _).trans L.qAfterP.fibreToTrisection_root

end Presentation

/-- The canonical Q-fibre map into the existing two-marking ring. -/
def qFibreToT2 : L.QFibreAlgebra →+* L.T2 :=
  L.qAfterPAlgebraEquiv.toRingHom.comp
    (fibreCoefficientMap (algebraMap L.S L.T) L.a1 L.a3 L.markedQx)

@[simp] theorem qFibreToT2_base (a : L.S) :
    L.qFibreToT2 (algebraMap L.S L.QFibreAlgebra a) = algebraMap L.S L.T2 a := by
  rw [qFibreToT2, RingHom.comp_apply, fibreCoefficientMap_base]
  exact (L.qAfterPAlgebraEquiv.commutes (algebraMap L.S L.T a)).trans
    (IsScalarTower.algebraMap_apply L.S L.T L.T2 a).symm

@[simp] theorem qFibreToT2_root :
    L.qFibreToT2 (fibreRoot L.a1 L.a3 L.markedQx) = L.qLiftPx := by
  rw [qFibreToT2, RingHom.comp_apply, fibreCoefficientMap_root]
  exact L.qAfterPAlgebraEquiv_root

-- Mathlib v4.34: this declaration takes longer to elaborate.
set_option maxHeartbeats 1600000 in
/-- Actual ring pushout for the second marking over the actual first extension. -/
theorem twoMarking_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap L.S L.T))
      (CommRingCat.ofHom (algebraMap L.S L.QFibreAlgebra))
      (CommRingCat.ofHom (algebraMap L.T L.T2))
      (CommRingCat.ofHom L.qFibreToT2) := by
  apply (fibreCoefficient_isPushout (algebraMap L.S L.T) L.a1 L.a3 L.markedQx).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
      L.qAfterPAlgebraEquiv.toRingEquiv.toCommRingCatIso
  · simp
  · simp
  · apply CommRingCat.hom_ext
    exact L.qAfterPAlgebraEquiv.toAlgHom.comp_algebraMap
  · rfl

/-- The next level keeps the exact inverse of the existing coefficient lambda. -/
theorem next_inverseLambda : L.next.inverseLambda = algebraMap L.S L.T2 L.inverseLambda :=
  L.coefficientChange_inverseLambda (algebraMap L.S L.T2)

/-- The P marking used by next is the original first lift transported to T2. -/
theorem next_markedPx :
    L.next.markedPx = algebraMap L.T L.T2 L.liftPx := by
  rw [markedPx, next_inverseLambda, liftPx, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply]
  rfl

theorem next_markedPy :
    L.next.markedPy = algebraMap L.T L.T2 L.liftPy := by
  rw [markedPy, next_inverseLambda, liftPy, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply]
  rfl

/-- The Q root under the actual pushout map is exactly the marking used by next. -/
theorem qFibreToT2_root_next :
    L.qFibreToT2 (fibreRoot L.a1 L.a3 L.markedQx) = L.next.markedQx := by
  rw [qFibreToT2_root, qLiftPx, liftPx, markedQx, next_inverseLambda]
  have hInv : L.qAfterP.inverseLambda = algebraMap L.S L.T L.inverseLambda :=
    L.qLevel.coefficientChange_inverseLambda (algebraMap L.S L.T)
  rw [hInv]
  exact congrArg (fun b : L.T2 => @Mul.mul L.T2 inferInstance
      (show L.T2 from L.next.XQ) (@Pow.pow L.T2 ℕ inferInstance b 2))
    (IsScalarTower.algebraMap_apply L.S L.T L.T2 L.inverseLambda).symm

/-- The second lifted Y coordinate is likewise the exact next-level marking. -/
theorem qAfterP_liftPy_next : L.qLiftPy = L.next.markedQy := by
  rw [qLiftPy, liftPy, markedQy, next_inverseLambda]
  have hInv : L.qAfterP.inverseLambda = algebraMap L.S L.T L.inverseLambda :=
    L.qLevel.coefficientChange_inverseLambda (algebraMap L.S L.T)
  rw [hInv]
  exact congrArg (fun b : L.T2 => @Mul.mul L.T2 inferInstance
      (show L.T2 from L.next.YQ) (@Pow.pow L.T2 ℕ inferInstance b 3))
    (IsScalarTower.algebraMap_apply L.S L.T L.T2 L.inverseLambda).symm

/-- The actual Q-fibre map also retains the original Y marking. -/
theorem qFibreToT2_y_next :
    L.qFibreToT2 L.qLevel.fibreYCoordinate = L.next.markedQy := by
  let γ := L.qFibreToT2
  have hγΩ : TripleFormula.omegaPoly (algebraMap L.S L.T2 L.a1)
      (algebraMap L.S L.T2 L.a3) L.qLiftPx (γ L.qLevel.fibreYCoordinate) =
        algebraMap L.S L.T2 L.markedQy * TripleFormula.psi3 (algebraMap L.S L.T2 L.a1)
          (algebraMap L.S L.T2 L.a3) L.qLiftPx ^ 3 := by
    have h := congrArg γ (fibreY_omega L.a1 L.a3 L.markedQx L.markedQy
      L.qLevel.discriminant_isUnit L.qLevel.markedP_ring_equation L.qLevel.markedP_D_isUnit)
    simpa only [γ, map_omegaPoly, map_psi3, map_mul, map_pow, qFibreToT2_base,
      qFibreToT2_root] using! h
  have hΩ : TripleFormula.omegaPoly (algebraMap L.S L.T2 L.a1)
      (algebraMap L.S L.T2 L.a3) L.qLiftPx L.qLiftPy =
        algebraMap L.S L.T2 L.markedQy * TripleFormula.psi3 (algebraMap L.S L.T2 L.a1)
          (algebraMap L.S L.T2 L.a3) L.qLiftPx ^ 3 := by
    have h := L.qAfterP.liftPy_numerator
    simpa only [qAfterP_markedPy, ← IsScalarTower.algebraMap_apply] using! h
  have hK : IsUnit (omegaYCoefficient (algebraMap L.S L.T2 L.a1)
      (algebraMap L.S L.T2 L.a3) L.qLiftPx) := by
    have h := (fibreRoot_K_isUnit L.a1 L.a3 L.markedQx L.markedQy
      L.qLevel.discriminant_isUnit L.qLevel.markedP_ring_equation L.qLevel.markedP_D_isUnit).map γ
    simpa only [γ, omegaYCoefficient, map_sub, map_add, map_neg, map_mul, map_pow,
      map_ofNat, qFibreToT2_base, qFibreToT2_root] using h
  have hy : γ L.qLevel.fibreYCoordinate = L.qLiftPy := by
    apply hK.mul_left_cancel
    simpa only [omega_linear, add_left_inj] using! hγΩ.trans hΩ.symm
  exact hy.trans L.qAfterP_liftPy_next

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarking_isPushout
#print axioms VasiuICM.UniformTrisection.TowerLevel.qFibreToT2_root_next
#print axioms VasiuICM.UniformTrisection.TowerLevel.next_markedPx

#print axioms VasiuICM.UniformTrisection.TowerLevel.qFibreToT2_y_next
#print axioms VasiuICM.UniformTrisection.TowerLevel.next_markedPy
