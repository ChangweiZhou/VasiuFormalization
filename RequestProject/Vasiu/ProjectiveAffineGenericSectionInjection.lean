import RequestProject.Vasiu.OriginalAffineGenericDifferential
import RequestProject.Vasiu.ProjectiveAffineGenericDifferentialInjection

/-! Genuine original differential SECTION injection on every nonempty affine
subopen of either target chart; no replacement differential model in the result. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem affineSubopen_genericDifferentialSection_injective
    (K : Type u) [Field K] (i j : Fin 2) (hij : i ≠ j)
    (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i))
    (hVa : IsAffineOpen V) [Nonempty V] :
    letI := p1_isIntegral K
    Function.Injective (originalAffineGenericDifferential (p1Struct K) V hVa) := by
  letI := p1_isIntegral K
  letI := (p1Struct K).sectionsAlgebra V
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI := originalSection_generic_tower K (p1Struct K) V hVa
  intro s t hst
  apply (affineKaehlerSectionsEquiv (p1Struct K) V hVa).symm.injective
  apply affineSubopen_genericDifferential_injective K i j hij V hV hVa
  exact hst

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.affineSubopen_genericDifferentialSection_injective
