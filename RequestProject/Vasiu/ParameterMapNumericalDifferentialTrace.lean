import RequestProject.Vasiu.ChosenOriginalDifferentialSheafTrace
import RequestProject.Vasiu.OriginalNumericalDifferentialTrace

/-! Numerical H1 and original module-Ext traces with NO supplied sheaf trace.
Both use the SAME chosen global differential trace for the supplied actual g.
No new parameter map/frame, native H1 K-action, or exact-forget injectivity is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine
variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX)
local instance : IsIntegral (P1Proj K) := p1_isIntegral K
local instance : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat

def parameterMapDifferentialH1Trace :
    letI : Algebra (P1Proj K).functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Algebra.IsSeparable (P1Proj K).functionField X.functionField →
      (((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj sX.kaehler).H' 1 ⊤ →+ K) := by
  letI : Algebra (P1Proj K).functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  exact originalDifferentialH1Trace K sX g hg (parameterMapDifferentialSheafTrace K sX g hg hsep)

theorem parameterMapDifferentialH1Trace_apply_class :
    letI : Algebra (P1Proj K).functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField)
      (c : Γ(sX.kaehler,sourceChartOverlap K g)),
      parameterMapDifferentialH1Trace K sX g hg hsep
        (originalDifferentialMayerVietorisClass sX (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K)
          (finite_preimage_standardCharts K g).2.2 c) =
        originalOverlapTraceResidue K sX g hg (parameterMapDifferentialSheafTrace K sX g hg hsep) c := by
  letI : Algebra (P1Proj K).functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep c
  exact originalDifferentialH1Trace_apply_class K sX g hg
    (parameterMapDifferentialSheafTrace K sX g hg hsep) c

def parameterMapDifferentialExtTrace :
    letI : Algebra (P1Proj K).functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Algebra.IsSeparable (P1Proj K).functionField X.functionField →
      (Scheme.Modules.moduleDerivedSections sX.kaehler 1 →+ K) := by
  letI : Algebra (P1Proj K).functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  exact originalDifferentialExtTrace K sX g hg (parameterMapDifferentialSheafTrace K sX g hg hsep)

theorem parameterMapDifferentialExtTrace_apply :
    letI : Algebra (P1Proj K).functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField)
      (α : Scheme.Modules.moduleDerivedSections sX.kaehler 1),
      parameterMapDifferentialExtTrace K sX g hg hsep α =
        parameterMapDifferentialH1Trace K sX g hg hsep
          (moduleExtToAbelianH X sX.kaehler 1 α) := by
  intros
  rfl

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialH1Trace
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialH1Trace_apply_class
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialExtTrace
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialExtTrace_apply
