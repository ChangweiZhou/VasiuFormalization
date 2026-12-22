import RequestProject.Vasiu.RelativeGraphClosure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! The original chart is an actual open subscheme of its schematic graph
closure. The quasi-compactness assumption is explicit; no dense-open or
quasiprojectivity claim is inserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)

instance relativeChartGraph_isImmersion : IsImmersion (relativeChartGraph p q U a ha) := by
  haveI : IsImmersion (relativeChartGraph p q U a ha ≫ pullback.fst p q) := by
    simpa [relativeChartGraph] using! (inferInstance : IsImmersion U.ι)
  exact IsImmersion.of_comp (relativeChartGraph p q U a ha) (pullback.fst p q)

instance relativeChartGraph_quasiCompact [QuasiCompact U.ι] [QuasiSeparated q] :
    QuasiCompact (relativeChartGraph p q U a ha) := by
  haveI : QuasiCompact (relativeChartGraph p q U a ha ≫ pullback.fst p q) := by
    simpa [relativeChartGraph] using! (inferInstance : QuasiCompact U.ι)
  exact QuasiCompact.of_comp (relativeChartGraph p q U a ha) (pullback.fst p q)

instance relativeChartToGraphClosure_isOpenImmersion
    [QuasiCompact U.ι] [QuasiSeparated q] :
    IsOpenImmersion (relativeChartToGraphClosure p q U a ha) := by
  dsimp only [relativeChartToGraphClosure]
  infer_instance

end VasiuICM
#print axioms VasiuICM.relativeChartGraph_isImmersion
#print axioms VasiuICM.relativeChartGraph_quasiCompact
#print axioms VasiuICM.relativeChartToGraphClosure_isOpenImmersion
