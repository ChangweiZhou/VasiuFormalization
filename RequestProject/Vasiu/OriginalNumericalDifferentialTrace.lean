import RequestProject.Vasiu.OriginalOverlapTraceResidue
import RequestProject.Vasiu.OriginalDifferentialH1Functional
import RequestProject.Vasiu.ProjectiveLineTwoChartCover
import RequestProject.Vasiu.ModuleExtToAbelianH

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Numerical trace on ORIGINAL differential cohomology, using the actual
finite-map cover and an actual global sheaf trace. Chart vanishings, affineness,
and the cover are derived. This is additive; no K-action on native H'1 or
injectivity of the exact-forget comparison is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine
variable (K : Type u) [Field K] {X : Scheme.{u}}
  (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
  (hg : g ≫ p1Struct K = sX)
  (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)

local instance : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat

def originalDifferentialH1Trace :
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj sX.kaehler).H' 1 ⊤ →+ K := by
  let W := sourceChartOverlap K g
  letI := sX.sectionsAlgebra W
  letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
  exact originalDifferentialH1Functional sX (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
    (finite_preimage_standardCharts K g).2.2
    (originalOverlapTraceResidue K sX g hg T).toAddMonoidHom
    (originalOverlapTraceResidue_zeroRestriction K sX g hg T)
    (originalOverlapTraceResidue_oneRestriction K sX g hg T)
    (finite_preimage_standardCharts K g).1 (finite_preimage_standardCharts K g).2.1

theorem originalDifferentialH1Trace_apply_class
    (c : Γ(sX.kaehler,sourceChartOverlap K g)) :
    originalDifferentialH1Trace K sX g hg T
      (originalDifferentialMayerVietorisClass sX (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
        (finite_preimage_standardCharts K g).2.2 c) =
      originalOverlapTraceResidue K sX g hg T c := by
  let W := sourceChartOverlap K g
  letI := sX.sectionsAlgebra W
  letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
  exact originalDifferentialH1Functional_apply_class sX (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
    (finite_preimage_standardCharts K g).2.2
    (originalOverlapTraceResidue K sX g hg T).toAddMonoidHom
    (originalOverlapTraceResidue_zeroRestriction K sX g hg T)
    (originalOverlapTraceResidue_oneRestriction K sX g hg T)
    (finite_preimage_standardCharts K g).1 (finite_preimage_standardCharts K g).2.1 c

def originalDifferentialExtTrace :
    Scheme.Modules.moduleDerivedSections sX.kaehler 1 →+ K :=
  (originalDifferentialH1Trace K sX g hg T).comp
    (moduleExtToAbelianH X sX.kaehler 1)

theorem originalDifferentialExtTrace_apply
    (α : Scheme.Modules.moduleDerivedSections sX.kaehler 1) :
    originalDifferentialExtTrace K sX g hg T α =
      originalDifferentialH1Trace K sX g hg T
        (moduleExtToAbelianH X sX.kaehler 1 α) := rfl

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalDifferentialH1Trace
#print axioms VasiuICM.ProjectiveLine.originalDifferentialH1Trace_apply_class
#print axioms VasiuICM.ProjectiveLine.originalDifferentialExtTrace
