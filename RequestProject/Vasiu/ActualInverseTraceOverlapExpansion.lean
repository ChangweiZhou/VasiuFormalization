import RequestProject.Vasiu.ActualChartInverseTraceSections
import RequestProject.Vasiu.ChosenDifferentialTraceChart
import RequestProject.Vasiu.WholeChartTraceOverlapExpansion

/-! The SAME actual inverse-adjoint function now has its trace formula on
EVERY actual overlap function. Only actual whole bases and their produced
restricted overlap bases are intermediate inputs; no trace comparison is. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators
namespace VasiuICM.ProjectiveLine

 theorem exists_actualInverseTrace_overlap_expansion
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (ω : Γ(sX.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    (h : targetOverlap K ≤ Proj.basicOpen (P1Grading K) (Xc i))
    {ι : Type v} [Fintype ι] [DecidableEq ι] :
    letI := p1_isIntegral K
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let W := g ⁻¹ᵁ U
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (b : Module.Basis ι (Polynomial K) Γ(X,W))
      (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ targetOverlap K))
      (he : ∀ k, e k = resO (g.preimage_mono h) (b k))
      (hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField)
      (p : ι → Polynomial K),
    let T := parameterMapDifferentialSheafTrace K sX g hg hsep
    ∃ f : Γ(X,W),
      (∀ c : Γ(X,W), actualChartDifferentialTraceSections K sX g hg i j hij b
        ((f*c) • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
        chartPolynomialRingEquiv K i j hij (∑ k, p k * b.repr c k) •
          chartDifferentialGenerator K i j hij) ∧
      (∀ c : Γ(X,g ⁻¹ᵁ targetOverlap K),
        overlapTraceFunctionCoefficient K sX g T
          (resO (g.preimage_mono h) f)
          (sX.kaehler.presheaf.map
            (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) c =
        ∑ k, e.equivFun c k * targetOverlapDifferentialCoefficient K
          ((p1Struct K).kaehler.presheaf.map (homOfLE h).op
            (chartPolynomialRingEquiv K i j hij (p k) • chartDifferentialGenerator K i j hij))) := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  dsimp only
  intro b e he hsep p
  obtain ⟨f,hf⟩ := exists_actualChart_inverseTraceSections K sX ω hω g hg i j hij b hsep p
  refine ⟨f,hf,?_⟩
  apply wholeChart_trace_overlap_expansion K sX g
    (parameterMapDifferentialSheafTrace K sX g hg hsep) ω i j hij h b e he p f
  intro k
  rw [parameterMapDifferentialSheafTrace_chart K sX g hg i j hij b hsep]
  have hs : (∑ l, p l * b.repr (b k) l) = p k := by
    rw [Module.Basis.repr_self]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l hl hlk
      simp [Finsupp.single_apply, hlk, Ne.symm hlk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [hf (b k), hs]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualInverseTrace_overlap_expansion
