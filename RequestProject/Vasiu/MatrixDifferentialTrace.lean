import RequestProject.Vasiu.CoinducedHomModule
import RequestProject.Vasiu.MatrixDifferentialTraceKernel
import Mathlib.RingTheory.Kaehler.Basic

/-! Regular finite-free differential trace. Separability is not assumed.
The target is the original module Ω[P/K], with no artificial B-action.
The only B-action used is on its coinduced Hom module. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
variable (K : Type*) {P B : Type*} [CommRing K] [CommRing P] [CommRing B]
  [Algebra K P] [Algebra P B] [Algebra K B] [IsScalarTower K P B]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

local instance coHomKModule : Module K (CoHom P B Ω[P⁄K]) :=
  inferInstanceAs (Module K (B →ₗ[P] Ω[P⁄K]))

local instance coHomKBTower : IsScalarTower K B (CoHom P B Ω[P⁄K]) := by
  apply IsScalarTower.of_algebraMap_smul
  intro a φ
  apply CoHom.ext
  intro b
  change φ (algebraMap K B a * b) = a • φ b
  rw [IsScalarTower.algebraMap_apply K P B, ← Algebra.smul_def,
    CoHom.map_pSmul, algebraMap_smul]

def matrixDifferentialDerivation (e : Module.Basis ι P B) :
    Derivation K B (CoHom P B Ω[P⁄K]) where
  toFun c := CoHom.of
    { toFun := fun b => tracePair (Algebra.leftMulMatrix e b)
        (entryDerivative (KaehlerDifferential.D K P) (Algebra.leftMulMatrix e c))
      map_add' b b' := by rw [map_add, tracePair_add_left]
      map_smul' a b := by rw [map_smul, tracePair_smul_left]; rfl }
  map_add' c c' := by
    apply CoHom.ext
    intro b
    simp only [CoHom.add_apply, CoHom.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, tracePair_entryDerivative_add]
  map_smul' a c := by
    apply CoHom.ext
    intro b
    change tracePair (Algebra.leftMulMatrix e b)
        (entryDerivative (KaehlerDifferential.D K P) (Algebra.leftMulMatrix e (a • c))) =
      a • tracePair (Algebra.leftMulMatrix e b)
        (entryDerivative (KaehlerDifferential.D K P) (Algebra.leftMulMatrix e c))
    rw [AlgHom.map_smul_of_tower, tracePair_entryDerivative_smul]
  map_one_eq_zero' := by
    apply CoHom.ext
    intro b
    simp only [CoHom.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
      CoHom.zero_apply, map_one, tracePair_entryDerivative_one]
  leibniz' c d := by
    apply CoHom.ext
    intro b
    simp only [CoHom.of_apply, CoHom.add_apply, CoHom.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, tracePair_entryDerivative_mul, ← map_mul, ← map_mul, mul_comm b c]

def differentialTrace (e : Module.Basis ι P B) : Ω[B⁄K] →ₗ[P] Ω[P⁄K] :=
  CoHom.evalOne.comp ((matrixDifferentialDerivation K e).liftKaehlerDifferential.restrictScalars P)

theorem differentialTrace_smul_D (e : Module.Basis ι P B) (b c : B) :
    differentialTrace K e (b • KaehlerDifferential.D K B c) =
      tracePair (Algebra.leftMulMatrix e b)
        (entryDerivative (KaehlerDifferential.D K P) (Algebra.leftMulMatrix e c)) := by
  simp only [differentialTrace, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change (matrixDifferentialDerivation K e c) (b * 1) = _
  rw [mul_one]
  rfl

end VasiuICM.MatrixDifferentialTrace


#print axioms VasiuICM.MatrixDifferentialTrace.matrixDifferentialDerivation
#print axioms VasiuICM.MatrixDifferentialTrace.differentialTrace_smul_D
