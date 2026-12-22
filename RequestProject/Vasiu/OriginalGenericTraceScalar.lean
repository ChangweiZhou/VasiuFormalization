import RequestProject.Vasiu.OriginalAffineGenericDifferential
import RequestProject.Vasiu.FieldDifferentialTrace
import RequestProject.Vasiu.DominantFunctionFieldNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The generic trace projection formula for the LITERAL section scalar
pulled back by g. The generic scalar square is derived from germ naturality,
not supplied as a comparison premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

 theorem originalGenericTrace_pulledScalar
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) [IsDominant g] (hg : g ≫ sY = sX)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (g ⁻¹ᵁ V))
    [Nonempty V] [Nonempty (g ⁻¹ᵁ V)] :
    letI : Algebra K Y.functionField :=
      (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := ProjectiveLine.dominantFunctionField_original_tower K sX sY g hg
    ∀ [Module.Finite Y.functionField X.functionField]
      [Algebra.IsSeparable Y.functionField X.functionField]
      (a : Γ(Y,V)) (s : Γ(sX.kaehler,g ⁻¹ᵁ V)),
      FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) hW ((g.app V a) • s)) =
      (Y.germToFunctionField V a) •
        FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
          (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) hW s) := by
  letI : Algebra K Y.functionField :=
    (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI := ProjectiveLine.dominantFunctionField_original_tower K sX sY g hg
  intro _ _ a s
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ V)
  letI := ProjectiveLine.originalSection_generic_tower K sX (g ⁻¹ᵁ V) hW
  have hs := congrArg (fun f : Γ(Y,V) ⟶ X.functionField => f.hom a)
    (dominantFunctionFieldMap_germ g V)
  change (dominantFunctionFieldMap g).hom (Y.germToFunctionField V a) =
    X.germToFunctionField (g ⁻¹ᵁ V) (g.app V a) at hs
  rw [map_smul]
  change FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
      ((X.germToFunctionField (g ⁻¹ᵁ V) (g.app V a)) •
        originalAffineGenericDifferential sX (g ⁻¹ᵁ V) hW s) = _
  rw [← hs]
  change FieldDifferentialTrace.traceDifferential K Y.functionField X.functionField
      ((algebraMap Y.functionField X.functionField (Y.germToFunctionField V a)) •
        originalAffineGenericDifferential sX (g ⁻¹ᵁ V) hW s) = _
  rw [IsScalarTower.algebraMap_smul X.functionField]
  exact FieldDifferentialTrace.traceDifferential_smul K Y.functionField X.functionField
    (Y.germToFunctionField V a) _

end VasiuICM
#print axioms VasiuICM.originalGenericTrace_pulledScalar
