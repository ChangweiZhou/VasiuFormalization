import RequestProject.Vasiu.ActualAdjointDeligneHomOrbit
import RequestProject.Vasiu.DeligneConjugatedHomIndependence
import RequestProject.Vasiu.AffineGroupInnerHomNaturality
import RequestProject.Vasiu.AdjointExplicitFieldPointLift

/-! Surjectivity onto the full actual Deligne-Hom conjugacy orbit uses
universal-algebra independence, not merely the faithful 1+i evaluation. -/
noncomputable section
-- Mathlib v4.34: the change steps take longer to elaborate.
set_option maxHeartbeats 2000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura GL2Adjoint

theorem realMatrixPoint_direct (g : RealGL2) :
    realMatrixPoint g = Hom.pointsMap realLinearToBaseChange
      ((affineGroupPointsMulEquiv (Fin 2) ℝ).symm g) := by
  apply (pointsBaseChangeEquiv gl2 ℝ ℝ).injective
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simp only [realMatrixPoint, MulEquiv.apply_symm_apply]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change g i j = (Hom.pointsMap realLinearToBaseChange
    ((affineGroupPointsMulEquiv (Fin 2) ℝ).symm g))
      ((1 : ℝ) ⊗ₜ[ℚ] entry (Fin 2) ℚ i j)
  rw [Hom.pointsMap_apply]
  change g i j = pointOfMatrix (Fin 2) ℝ g
    (coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ
      ((1 : ℝ) ⊗ₜ[ℚ] entry (Fin 2) ℚ i j))
  rw [coordinateBaseChangeBialgEquiv_tmul, coordinateMap_entry]
  simp only [map_one, one_mul, pointOfMatrix_entry]

/-- The actual adjoint conjugation factors through the direct real GL2
conjugation, by full algebraic inner-Hom naturality. -/
theorem adjointConjugatedHom_direct (g : RealGL2) :
    Hom.comp (innerHom pgl2Real (realAdjointMatrixPoint g)) adjointH =
      Hom.comp (Hom.comp adjointQuotientReal realLinearToBaseChange)
        (directDeligneConjugate g) := by
  rw [realAdjointMatrixPoint, realMatrixPoint_direct, ← Hom.pointsMap_comp]
  change Hom.comp
    (innerHom pgl2Real (Hom.pointsMap
      (Hom.comp adjointQuotientReal realLinearToBaseChange)
      ((affineGroupPointsMulEquiv (Fin 2) ℝ).symm g)))
    (Hom.comp (Hom.comp adjointQuotientReal realLinearToBaseChange)
      DeligneTorus.inclusion) = _
  rw [← Hom.comp_assoc, innerHom_naturality, Hom.comp_assoc]
  rfl

/-- The full algebraic Hom is independent of the selected conjugator. -/
theorem hodgeAdjointHom_eq_conjugate_of_spec (J : HodgeDomain) (g : RealGL2)
    (hJ : J.val = g * hImaginaryMatrix * g⁻¹) :
    hodgeAdjointHom J = Hom.comp (innerHom pgl2Real (realAdjointMatrixPoint g)) adjointH := by
  change Hom.comp (innerHom pgl2Real
    (realAdjointMatrixPoint (hodgeConjugator J.val J.property))) adjointH = _
  rw [adjointConjugatedHom_direct, adjointConjugatedHom_direct]
  -- Mathlib Dec 2026: `congr 1` times out here.
  refine congrArg (Hom.comp (Hom.comp adjointQuotientReal realLinearToBaseChange)) ?_
  apply directDeligneConjugate_eq_of_complexStructure
  exact (hodgeConjugator_spec J.val J.property).symm.trans hJ

/-- Real-point surjectivity is supplied by the proved explicit field lift. -/
theorem realAdjointMatrixPoint_surjective : Function.Surjective realAdjointMatrixPoint := by
  intro y
  obtain ⟨q, hq⟩ := adjointQuotient_fieldPoints_surjective (F := ℝ)
    (pointsBaseChangeEquiv pgl2 ℝ ℝ y)
  refine ⟨affineGroupPointsMulEquiv (Fin 2) ℚ q, ?_⟩
  apply (pointsBaseChangeEquiv pgl2 ℝ ℝ).injective
  change pointsBaseChangeEquiv pgl2 ℝ ℝ
    (Hom.pointsMap (adjointQuotient.baseChange ℝ) (realMatrixPoint
      (affineGroupPointsMulEquiv (Fin 2) ℚ q))) = _
  rw [pointsBaseChangeEquiv_naturality]
  simpa only [realMatrixPoint, MulEquiv.symm_apply_apply,
    MulEquiv.apply_symm_apply] using hq

/-- Every full adjoint Deligne-Hom conjugate is produced by an actual Hodge
complex structure. The chosen conjugator is eliminated by a universal-point
Hopf-morphism equality, not by evaluating only at 1+i. -/
theorem hodgeToActualAdjointHomOrbit_surjective :
    Function.Surjective hodgeToActualAdjointHomOrbit := by
  rintro ⟨f, y, rfl⟩
  obtain ⟨g, hg⟩ := realAdjointMatrixPoint_surjective y
  let J : HodgeDomain := ⟨g * hImaginaryMatrix * g⁻¹, ⟨g, rfl⟩⟩
  refine ⟨J, ?_⟩
  apply Subtype.ext
  change hodgeAdjointHom J = Hom.comp (innerHom pgl2Real y) adjointH
  rw [← hg]
  change Hom.comp (innerHom pgl2Real
    (realAdjointMatrixPoint (hodgeConjugator J.val J.property))) adjointH = _
  rw [adjointConjugatedHom_direct, adjointConjugatedHom_direct]
  -- Mathlib Dec 2026: `congr 1` times out here.
  refine congrArg (Hom.comp (Hom.comp adjointQuotientReal realLinearToBaseChange)) ?_
  apply directDeligneConjugate_eq_of_complexStructure
  exact (hodgeConjugator_spec J.val J.property).symm

/-- The actual full algebraic adjoint Deligne conjugacy carrier. -/
def hodgeActualAdjointHomOrbitEquiv : HodgeDomain ≃ actualAdjointHomOrbit :=
  Equiv.ofBijective hodgeToActualAdjointHomOrbit
    ⟨fun _ _ he => hodgeAdjointHom_injective (congrArg Subtype.val he),
      hodgeToActualAdjointHomOrbit_surjective⟩

#print axioms realMatrixPoint_direct
#print axioms adjointConjugatedHom_direct
#print axioms hodgeAdjointHom_eq_conjugate_of_spec
#print axioms realAdjointMatrixPoint_surjective
#print axioms hodgeActualAdjointHomOrbitEquiv
end VasiuICM
