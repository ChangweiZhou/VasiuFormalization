import RequestProject.Vasiu.AffineGroupInnerHom
import RequestProject.Vasiu.DeligneOnePlusImaginaryEvaluation
import RequestProject.Vasiu.ModularCurveAdjointDatum

/-! A map into the real conjugacy orbit of the actual algebraic adjoint
Deligne morphism, with faithful 1+i evaluation. Surjectivity onto this full
Hom orbit is not asserted here. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura GL2Adjoint

def realMatrixPoint (g : RealGL2) : (gl2.baseChange ℝ).Points ℝ :=
  (pointsBaseChangeEquiv gl2 ℝ ℝ).symm
    ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g)

def realAdjointMatrixPoint (g : RealGL2) : pgl2Real.Points ℝ :=
  Hom.pointsMap adjointQuotientReal (realMatrixPoint g)

def actualAdjointHomOrbit : Set (AffineGroupHopf.Hom DeligneTorus.affineGroup pgl2Real) :=
  Set.range (fun g : pgl2Real.Points ℝ => Hom.comp (innerHom pgl2Real g) adjointH)

def hodgeAdjointHom (J : HodgeDomain) : AffineGroupHopf.Hom DeligneTorus.affineGroup pgl2Real :=
  Hom.comp (innerHom pgl2Real
    (realAdjointMatrixPoint (hodgeConjugator J.val J.property))) adjointH

theorem hodgeAdjointHom_mem (J : HodgeDomain) :
    hodgeAdjointHom J ∈ actualAdjointHomOrbit :=
  ⟨realAdjointMatrixPoint (hodgeConjugator J.val J.property), rfl⟩

private theorem points_mapAlg_self (G : AffineGroupHopf ℝ) (g : G.Points ℝ) :
    Points.mapAlg G (Algebra.ofId ℝ ℝ) g = g := by
  apply Points.ext
  intro a
  change algebraMap ℝ ℝ (g a) = g a
  simp

private theorem hComplexUnitMatrix_baseChange_readback (z : ℂˣ) :
    affineGroupPointsMulEquiv (Fin 2) ℚ
      (pointsBaseChangeEquiv gl2 ℝ ℝ
        (Hom.pointsMap h (DeligneTorus.complexUnitRealPoint z))) =
      hComplexUnitMatrix z := by
  simp only [hComplexUnitMatrix, affineGroupBaseChangePointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- Evaluation uses the actual original adjointH and actual inner Hopf Hom. -/
theorem hodgeAdjointHom_onePlus_evaluation (J : HodgeDomain) :
    pointsBaseChangeEquiv pgl2 ℝ ℝ
      (Hom.pointsMap (hodgeAdjointHom J)
        (DeligneTorus.complexUnitRealPoint onePlusImaginaryUnit)) =
      Hom.pointsMap adjointQuotient (hodgeOnePlusPoint J) := by
  rw [hodgeAdjointHom, Hom.pointsMap_comp, innerHom_pointsMap,
    points_mapAlg_self]
  rw [adjointH_factorization, Hom.pointsMap_comp]
  change pointsBaseChangeEquiv pgl2 ℝ ℝ
    (Hom.pointsMap adjointQuotientReal
      (realMatrixPoint (hodgeConjugator J.val J.property)) *
      Hom.pointsMap adjointQuotientReal (Hom.pointsMap h
        (DeligneTorus.complexUnitRealPoint onePlusImaginaryUnit)) *
      (Hom.pointsMap adjointQuotientReal
        (realMatrixPoint (hodgeConjugator J.val J.property)))⁻¹) = _
  rw [← map_inv, ← map_mul, ← map_mul]
  rw [show adjointQuotientReal = adjointQuotient.baseChange ℝ from rfl,
    pointsBaseChangeEquiv_naturality]
  congr 1
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simp only [map_mul, map_inv, realMatrixPoint, MulEquiv.apply_symm_apply,
    hodgeOnePlusPoint]
  rw [hComplexUnitMatrix_baseChange_readback]
  exact h_onePlusImaginary_conjugate J

/-- Distinct actual Hodge complex structures give distinct full algebraic
adjoint Deligne morphisms; only a necessary evaluation is used for this direction. -/
theorem hodgeAdjointHom_injective : Function.Injective hodgeAdjointHom := by
  intro J K he
  apply adjoint_hodgeOnePlusPoint_injective
  have hh := congrArg (fun f : AffineGroupHopf.Hom DeligneTorus.affineGroup pgl2Real =>
    pointsBaseChangeEquiv pgl2 ℝ ℝ (Hom.pointsMap f
      (DeligneTorus.complexUnitRealPoint onePlusImaginaryUnit))) he
  simpa only [hodgeAdjointHom_onePlus_evaluation] using! hh

def hodgeToActualAdjointHomOrbit : HodgeDomain → actualAdjointHomOrbit :=
  fun J => ⟨hodgeAdjointHom J, hodgeAdjointHom_mem J⟩

#print axioms hodgeAdjointHom_mem
#print axioms hodgeAdjointHom_onePlus_evaluation
#print axioms hodgeAdjointHom_injective
end VasiuICM
