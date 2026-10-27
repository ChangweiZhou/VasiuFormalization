import RequestProject.Vasiu.ActualInverseTraceOverlapExpansion
import RequestProject.Vasiu.TargetOverlapTraceSumCoefficients

/-! Actual overlap functions are separated by the SAME chosen trace pairing.
Tests are PRODUCED from the genuine inverse adjoint at polynomial delta
vectors, and their formulas hold on every overlap function. No overlap
perfectness, trace-test separation, or generic-field comparison is assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

 theorem overlapTraceFunctionCoefficient_comm (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (w : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K))
    (f c : Γ(X,g ⁻¹ᵁ targetOverlap K)) :
    overlapTraceFunctionCoefficient K sX g T f w c =
      overlapTraceFunctionCoefficient K sX g T c w f := by
  rw [overlapTraceFunctionCoefficient_apply, overlapTraceFunctionCoefficient_apply, mul_comm f c]

 theorem actualOverlapTraceCoefficient_separates
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (ω : Γ(sX.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX)
    {ι : Type v} [Fintype ι] [DecidableEq ι] :
    letI := p1_isIntegral K
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ targetOverlap K))
      (he : ∀ k, e k = resO (g.preimage_mono inf_le_left) (b k))
      (hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField),
    let T := parameterMapDifferentialSheafTrace K sX g hg hsep
    let w := sX.kaehler.presheaf.map
      (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω
    ∀ f f' : Γ(X,g ⁻¹ᵁ targetOverlap K),
      (∀ c : Γ(X,g ⁻¹ᵁ targetOverlap K),
        overlapTraceFunctionCoefficient K sX g T f w c =
          overlapTraceFunctionCoefficient K sX g T f' w c) → f = f' := by
  letI := p1_isIntegral K
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  intro b e he hsep
  dsimp only
  intro f f' htest
  apply e.equivFun.injective
  funext k
  obtain ⟨a,haLocal,ha⟩ := exists_actualInverseTrace_overlap_expansion K sX ω hω g hg
    0 1 zero_ne_one_fin2 inf_le_left b e he hsep (Pi.single k 1)
  have hdelta (c : Γ(X,g ⁻¹ᵁ targetOverlap K)) :
      overlapTraceFunctionCoefficient K sX g
        (parameterMapDifferentialSheafTrace K sX g hg hsep)
        (resO (g.preimage_mono inf_le_left) a)
        (sX.kaehler.presheaf.map
          (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) c = e.equivFun c k := by
    rw [ha c, targetOverlap_zero_trace_sum]
    simp [polynomialVector, dotProduct, Pi.single_apply]
  rw [← hdelta f, ← hdelta f']
  rw [overlapTraceFunctionCoefficient_comm K sX g _ _ _ f,
    overlapTraceFunctionCoefficient_comm K sX g _ _ _ f']
  exact htest _

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.actualOverlapTraceCoefficient_separates
