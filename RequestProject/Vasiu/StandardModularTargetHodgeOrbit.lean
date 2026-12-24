import RequestProject.Vasiu.StandardModularHodgeConjugacyDetermination
import RequestProject.Vasiu.ModularCurveToricTargetHodgeCompatibility
import RequestProject.Vasiu.ModularCurveComplexUniformization

/-!
# The represented conjugacy orbit of the exact target Hodge morphism

The carrier consists of actual represented conjugates of the fixed target h
in GL2 x Gm. Evaluation at i, followed by the actual cover projection, gives
an equivalence with the existing modular Hodge domain. The central torus
component of this exact h is trivial; arbitrary Deligne morphisms are not
asserted to be determined by i. No independently supplied canonical-model
index domain or canonical scheme is identified in this file.
-/

noncomputable section
namespace VasiuICM
open AffineGroupHopf
open scoped TensorProduct

namespace AffineGroupHopf.Hom

private theorem pointsMap_mapAlg_real {S T : AffineGroupHopf.{0, 0} ℝ}
    (f : AffineGroupHopf.Hom S T) {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (α : A →ₐ[ℝ] B) (s : S.Points A) :
    pointsMap f (Points.mapAlg S α s) = Points.mapAlg T α (pointsMap f s) := rfl

theorem realConjugate_postcomp {S T U : AffineGroupHopf.{0, 0} ℝ}
    (φ : AffineGroupHopf.Hom T U) (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T) :
    Hom.comp φ (realConjugate t f) =
      realConjugate (pointsMap φ t) (Hom.comp φ f) := by
  apply ext_of_pointsMap_universal
  simp only [realConjugate_pointsMap, pointsMap_comp,
    map_mul, map_inv, pointsMap_mapAlg_real]

@[simp] theorem realConjugate_one {S T : AffineGroupHopf.{0, 0} ℝ}
    (f : AffineGroupHopf.Hom S T) : realConjugate 1 f = f := by
  apply ext_of_pointsMap_universal
  simp

theorem realConjugate_mul {S T : AffineGroupHopf.{0, 0} ℝ}
    (t u : T.Points ℝ) (f : AffineGroupHopf.Hom S T) :
    realConjugate (t * u) f = realConjugate t (realConjugate u f) := by
  apply ext_of_pointsMap_universal
  simp only [realConjugate_pointsMap, map_mul]
  group

@[simp] theorem realConjugate_realPoint {S T : AffineGroupHopf.{0, 0} ℝ}
    (t : T.Points ℝ) (f : AffineGroupHopf.Hom S T) (s : S.Points ℝ) :
    pointsMap (realConjugate t f) s = t * pointsMap f s * t⁻¹ := by
  rw [realConjugate_pointsMap]
  have ht : Points.mapAlg T (Algebra.ofId ℝ ℝ) t = t := by
    apply Points.ext
    intro x
    rfl
  rw [ht]

end AffineGroupHopf.Hom

namespace StandardModularTargetHodgeOrbit
open ModularCurveShimura

/-- The actual cover real-point matrix equivalence. -/
def coverMatrix : realBaseChange.Points ℝ ≃* RealGL2 :=
  (GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv (Fin 2) ℚ ℝ ℝ).trans
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ)

@[simp] theorem coverMatrix_realCoverPoint (g : RealGL2) :
    coverMatrix (realCoverPoint g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [coverMatrix, GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  change (Hom.pointsMap realLinearToBaseChange (realMatrixPoint g))
    ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = g i j
  rw [Hom.pointsMap_apply]
  change realMatrixPoint g
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ
      ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp only [map_one, one_mul]
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℝ g i j

@[simp] theorem realCoverPoint_coverMatrix (t : realBaseChange.Points ℝ) :
    realCoverPoint (coverMatrix t) = t := by
  apply coverMatrix.injective
  exact coverMatrix_realCoverPoint _

/-- The actual first projection followed by its matrix realization. -/
def targetCoverMatrix : ModularCurveToricTarget.realGroup.Points ℝ →* RealGL2 :=
  coverMatrix.toMonoidHom.comp
    (Hom.pointsMap (directProductFst realBaseChange (multiplicativeGroup ℝ)))

/-- A real target point lifting a matrix, with trivial central coordinate. -/
def targetMatrixPoint (g : RealGL2) : ModularCurveToricTarget.realGroup.Points ℝ :=
  pointsDirectProductEquiv.symm (realCoverPoint g, 1)

@[simp] theorem targetCoverMatrix_targetMatrixPoint (g : RealGL2) :
    targetCoverMatrix (targetMatrixPoint g) = g := by
  change coverMatrix (pointsDirectProductEquiv (pointsDirectProductEquiv.symm
    (realCoverPoint g, (1 : (multiplicativeGroup ℝ).Points ℝ)))).1 = g
  simp

@[simp] theorem trivialTorusH_points {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : DeligneTorus.affineGroup.Points A) :
    Hom.pointsMap ModularCurveToricTarget.trivialTorusH s = 1 := by
  apply Points.ext
  intro x
  change s (algebraMap ℝ DeligneTorus.affineGroup.Coord
    (Coalgebra.counit (R := ℝ) x)) = algebraMap ℝ A (Coalgebra.counit (R := ℝ) x)
  exact (Points.toAlgHom s).commutes _

/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
private theorem conj_one_points_aux {A : Type} [CommRing A] [Algebra ℝ A]
    (s : (multiplicativeGroup ℝ).Points A) : s * 1 * s⁻¹ = 1 := by
  rw [mul_one, mul_inv_cancel]

private theorem conjugate_trivialTorusH (t : (multiplicativeGroup ℝ).Points ℝ) :
    Hom.realConjugate t ModularCurveToricTarget.trivialTorusH =
      ModularCurveToricTarget.trivialTorusH := by
  apply Hom.ext_of_pointsMap_universal
  simp
  all_goals exact conj_one_points_aux _

private theorem target_h_snd :
    Hom.comp (directProductSnd realBaseChange (multiplicativeGroup ℝ))
      ModularCurveToricTarget.h = ModularCurveToricTarget.trivialTorusH :=
  snd_comp_pair _ _ _ _

/-- Within the exact represented target orbit, the projected value at i
uniquely determines the full morphism, including its fixed toric component. -/
theorem targetConjugate_eq_of_matrix_conj_eq
    (t u : ModularCurveToricTarget.realGroup.Points ℝ)
    (hJ : targetCoverMatrix t * hImaginaryMatrix * (targetCoverMatrix t)⁻¹ =
      targetCoverMatrix u * hImaginaryMatrix * (targetCoverMatrix u)⁻¹) :
    Hom.realConjugate t ModularCurveToricTarget.h =
      Hom.realConjugate u ModularCurveToricTarget.h := by
  apply AffineGroupHopf.hom_ext realBaseChange (multiplicativeGroup ℝ)
  · change Hom.comp (directProductFst realBaseChange (multiplicativeGroup ℝ))
        (Hom.realConjugate t ModularCurveToricTarget.h) =
      Hom.comp (directProductFst realBaseChange (multiplicativeGroup ℝ))
        (Hom.realConjugate u ModularCurveToricTarget.h)
    rw [Hom.realConjugate_postcomp, Hom.realConjugate_postcomp,
      ModularCurveToricTarget.h_projects_to_modular_h]
    have hh := realConjugate_h_eq_of_hImaginary_eq hJ
    have hSimpa := hh
    simp only [targetCoverMatrix, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      realCoverPoint_coverMatrix] at hSimpa ⊢
    exact hSimpa
  · change Hom.comp (directProductSnd realBaseChange (multiplicativeGroup ℝ))
        (Hom.realConjugate t ModularCurveToricTarget.h) =
      Hom.comp (directProductSnd realBaseChange (multiplicativeGroup ℝ))
        (Hom.realConjugate u ModularCurveToricTarget.h)
    rw [Hom.realConjugate_postcomp, Hom.realConjugate_postcomp,
      target_h_snd, conjugate_trivialTorusH, conjugate_trivialTorusH]

/-- The actual Type-0 orbit of the exact target Hodge morphism. -/
def TargetHodgeOrbit :=
  {f : AffineGroupHopf.Hom DeligneTorus.affineGroup ModularCurveToricTarget.realGroup //
    ∃ t : ModularCurveToricTarget.realGroup.Points ℝ,
      f = Hom.realConjugate t ModularCurveToricTarget.h}

/-- Evaluation followed by the represented cover projection. -/
def imaginaryMatrix (f : AffineGroupHopf.Hom DeligneTorus.affineGroup ModularCurveToricTarget.realGroup) :
    RealGL2 := targetCoverMatrix (Hom.pointsMap f DeligneTorus.imaginaryRealPoint)

@[simp] theorem imaginaryMatrix_conjugate
    (t : ModularCurveToricTarget.realGroup.Points ℝ) :
    imaginaryMatrix (Hom.realConjugate t ModularCurveToricTarget.h) =
      targetCoverMatrix t * hImaginaryMatrix * (targetCoverMatrix t)⁻¹ := by
  simp only [imaginaryMatrix, Hom.realConjugate_realPoint, map_mul, map_inv]
  -- Mathlib Dec 2026: `congr 2` times out here; peel the two outer factors directly.
  refine congrArg (· * _) (congrArg (_ * ·) ?_)
  change coverMatrix (Hom.pointsMap
    (Hom.comp (directProductFst realBaseChange (multiplicativeGroup ℝ))
      ModularCurveToricTarget.h) DeligneTorus.imaginaryRealPoint) = hImaginaryMatrix
  rw [ModularCurveToricTarget.h_projects_to_modular_h]
  rfl

/-- The existing modular domain maps to actual represented target conjugates. -/
def ofHodgeDomain (J : HodgeDomain) : TargetHodgeOrbit :=
  ⟨Hom.realConjugate (targetMatrixPoint (hodgeConjugator J.val J.property))
    ModularCurveToricTarget.h, targetMatrixPoint (hodgeConjugator J.val J.property), rfl⟩

/-- The orbit maps to the existing domain by actual evaluation at i. -/
def toHodgeDomain (f : TargetHodgeOrbit) : HodgeDomain :=
  ⟨imaginaryMatrix f.val, by
    obtain ⟨t, ht⟩ := f.property
    rw [ht, imaginaryMatrix_conjugate]
    exact ⟨targetCoverMatrix t, rfl⟩⟩

@[simp] theorem toHodgeDomain_ofHodgeDomain (J : HodgeDomain) :
    toHodgeDomain (ofHodgeDomain J) = J := by
  apply Subtype.ext
  change imaginaryMatrix (Hom.realConjugate _ _) = J.val
  rw [imaginaryMatrix_conjugate, targetCoverMatrix_targetMatrixPoint]
  exact (hodgeConjugator_spec _ _).symm

@[simp] theorem ofHodgeDomain_toHodgeDomain (f : TargetHodgeOrbit) :
    ofHodgeDomain (toHodgeDomain f) = f := by
  obtain ⟨f, t, rfl⟩ := f
  apply Subtype.ext
  apply targetConjugate_eq_of_matrix_conj_eq
  rw [targetCoverMatrix_targetMatrixPoint, ← hodgeConjugator_spec]
  exact imaginaryMatrix_conjugate t

/-- An equivalence with the genuine represented orbit of the exact target h.
It does not identify an arbitrary independently supplied production index. -/
def hodgeDomainEquiv : HodgeDomain ≃ TargetHodgeOrbit where
  toFun := ofHodgeDomain
  invFun := toHodgeDomain
  left_inv := toHodgeDomain_ofHodgeDomain
  right_inv := ofHodgeDomain_toHodgeDomain

/-- Actual conjugation by real target points preserves the represented orbit. -/
def conjugate (t : ModularCurveToricTarget.realGroup.Points ℝ)
    (f : TargetHodgeOrbit) : TargetHodgeOrbit :=
  ⟨Hom.realConjugate t f.val, by
    obtain ⟨u, hu⟩ := f.property
    exact ⟨t * u, by rw [hu, Hom.realConjugate_mul]⟩⟩

instance : MulAction (ModularCurveToricTarget.realGroup.Points ℝ) TargetHodgeOrbit where
  smul := conjugate
  one_smul f := by apply Subtype.ext; exact Hom.realConjugate_one f.val
  mul_smul t u f := by apply Subtype.ext; exact Hom.realConjugate_mul t u f.val

/-- The equivalence intertwines the actual target real conjugation action
with conjugation through the actual first projection. -/
theorem toHodgeDomain_conjugate (t : ModularCurveToricTarget.realGroup.Points ℝ)
    (f : TargetHodgeOrbit) :
    (toHodgeDomain (t • f)).val = targetCoverMatrix t * (toHodgeDomain f).val *
      (targetCoverMatrix t)⁻¹ := by
  change imaginaryMatrix (Hom.realConjugate t f.val) = _
  simp only [imaginaryMatrix, Hom.realConjugate_realPoint, map_mul, map_inv]
  rfl

end StandardModularTargetHodgeOrbit
end VasiuICM

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.targetConjugate_eq_of_matrix_conj_eq
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.hodgeDomainEquiv
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.toHodgeDomain_conjugate
