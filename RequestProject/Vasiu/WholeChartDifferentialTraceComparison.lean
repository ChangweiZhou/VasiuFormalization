import RequestProject.Vasiu.MatrixDifferentialTraceNaturality
import RequestProject.Vasiu.MatrixFieldDifferentialTraceComparison
import RequestProject.Vasiu.WholeChartLeftMulMatrix

/-! Actual whole finite-chart basis localization compares regular matrix
trace with canonical generic differential trace. No comparison or
regularity premise is supplied. -/
noncomputable section
universe v
open VasiuICM.RationalExtension
namespace VasiuICM.MatrixDifferentialTrace
variable (K P B E F : Type*)
  [CommRing K] [CommRing P] [IsDomain P] [CommRing B] [IsDomain B]
  [Algebra K P] [Algebra P B] [Algebra K B] [IsScalarTower K P B]
  [Module.Finite P B] [Module.IsTorsionFree P B]
  [Field E] [Algebra P E] [IsFractionRing P E] [Algebra K E] [IsScalarTower K P E]
  [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Algebra K F] [IsScalarTower K B F] [IsScalarTower K E F]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem differentialTrace_localization_smul_D (e : Module.Basis ι P B) (b c : B) :
    KaehlerDifferential.map K K P E
        (differentialTrace K e (b • KaehlerDifferential.D K B c)) =
      differentialTrace K (wholeChartFractionBasis P B E F e)
        (KaehlerDifferential.map K K B F (b • KaehlerDifferential.D K B c)) := by
  rw [differentialTrace_smul_D, kaehlerMap_tracePair_entryDerivative,
    map_smul, KaehlerDifferential.map_D]
  rw [← algebraMap_smul F b, differentialTrace_smul_D,
    wholeChartFractionBasis_leftMulMatrix, wholeChartFractionBasis_leftMulMatrix]

theorem differentialTrace_localization (e : Module.Basis ι P B) (ω : Ω[B⁄K]) :
    KaehlerDifferential.map K K P E (differentialTrace K e ω) =
      differentialTrace K (wholeChartFractionBasis P B E F e)
        (KaehlerDifferential.map K K B F ω) := by
  have hω : ∀ b : B,
      KaehlerDifferential.map K K P E (differentialTrace K e (b • ω)) =
        differentialTrace K (wholeChartFractionBasis P B E F e)
          (KaehlerDifferential.map K K B F (b • ω)) := by
    have hm : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hm using Submodule.span_induction with
    | mem ω h =>
        obtain ⟨c, rfl⟩ := h
        intro b
        exact differentialTrace_localization_smul_D K P B E F e b c
    | zero => intro b; simp only [smul_zero, map_zero]
    | add ω η hω hη ihω ihη =>
        intro b
        simp only [smul_add, map_add, ihω b, ihη b]
    | smul a ω hω ih =>
        intro b
        simpa only [smul_smul] using! ih (b*a)
  simpa only [one_smul] using! hω 1

theorem differentialTrace_eq_genericTrace [Algebra.IsSeparable E F]
    (e : Module.Basis ι P B) (ω : Ω[B⁄K]) :
    letI : Module.Finite E F := finite_wholeChartFractionField P B E F e
    KaehlerDifferential.map K K P E (differentialTrace K e ω) =
      FieldDifferentialTrace.traceDifferential K E F
        (KaehlerDifferential.map K K B F ω) := by
  letI : Module.Finite E F := finite_wholeChartFractionField P B E F e
  rw [differentialTrace_localization K P B E F e ω,
    differentialTrace_eq_fieldTrace]

end VasiuICM.MatrixDifferentialTrace


#print axioms VasiuICM.MatrixDifferentialTrace.differentialTrace_localization
#print axioms VasiuICM.MatrixDifferentialTrace.differentialTrace_eq_genericTrace
