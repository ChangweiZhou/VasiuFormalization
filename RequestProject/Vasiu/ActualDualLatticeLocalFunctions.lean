import RequestProject.Vasiu.ActualOverlapTraceSeparation
import RequestProject.Vasiu.LaurentDualLatticePairing

/-! Actual dual-lattice polynomials produce SAME local inverse-adjoint
functions which agree on the whole overlap. Compatibility follows from the
literal differential transition and produced delta-test trace separation.
The zero-chart all-overlap coefficient formula is retained for final gluing. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

 theorem actualDualLattice_localFunctions
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (ω : Γ(sX.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX)
    {ι : Type v} [Fintype ι] [DecidableEq ι] :
    letI := p1_isIntegral K
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (b₀ : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (b₁ : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U₁ K))
      (e₀ e₁ : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ targetOverlap K))
      (he₀ : ∀ k, e₀ k = resO (g.preimage_mono inf_le_left) (b₀ k))
      (he₁ : ∀ k, e₁ k = resO (g.preimage_mono inf_le_right) (b₁ k))
      (hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField)
      (p₀ pInf : ι → Polynomial K),
      (inversePolynomialVector pInf = fun i => -LaurentPolynomial.T (2 : ℤ) *
        ((e₀.toMatrix e₁).transpose.mulVec (polynomialVector p₀)) i) →
    let T := parameterMapDifferentialSheafTrace K sX g hg hsep
    let w := sX.kaehler.presheaf.map
      (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω
    ∃ (f₀ : Γ(X,g ⁻¹ᵁ U₀ K)) (f₁ : Γ(X,g ⁻¹ᵁ U₁ K)),
      resO (g.preimage_mono inf_le_left) f₀ = resO (g.preimage_mono inf_le_right) f₁ ∧
      ∀ c : Γ(X,g ⁻¹ᵁ targetOverlap K),
        overlapTraceFunctionCoefficient K sX g T
          (resO (g.preimage_mono inf_le_left) f₀) w c =
          dotProduct (polynomialVector p₀) (e₀.equivFun c) := by
  letI := p1_isIntegral K
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  intro b₀ b₁ e₀ e₁ he₀ he₁ hsep p₀ pInf hdual
  dsimp only
  obtain ⟨f₀,hf₀Local,hf₀⟩ := exists_actualInverseTrace_overlap_expansion K sX ω hω g hg
    0 1 zero_ne_one_fin2 inf_le_left b₀ e₀ he₀ hsep p₀
  obtain ⟨f₁,hf₁Local,hf₁⟩ := exists_actualInverseTrace_overlap_expansion K sX ω hω g hg
    1 0 one_ne_zero_fin2 inf_le_right b₁ e₁ he₁ hsep pInf
  have hzero (c : Γ(X,g ⁻¹ᵁ targetOverlap K)) :
      overlapTraceFunctionCoefficient K sX g
        (parameterMapDifferentialSheafTrace K sX g hg hsep)
        (resO (g.preimage_mono inf_le_left) f₀)
        (sX.kaehler.presheaf.map
          (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) c =
        dotProduct (polynomialVector p₀) (e₀.equivFun c) := by
    rw [hf₀ c, targetOverlap_zero_trace_sum]
  refine ⟨f₀,f₁,?_,hzero⟩
  apply actualOverlapTraceCoefficient_separates K sX ω hω g hg b₀ e₀ he₀ hsep
  intro c
  rw [hzero c, hf₁ c, targetOverlap_one_trace_sum]
  have hp := dualLattice_polynomial_pairing (e₀.toMatrix e₁) p₀ pInf hdual (e₁.equivFun c)
  have hc := Module.Basis.toMatrix_mulVec_repr (b := e₁) (b' := e₀) c
  change (e₀.toMatrix e₁).mulVec (e₁.equivFun c) = e₀.equivFun c at hc
  rw [hc] at hp
  exact hp.symm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.actualDualLattice_localFunctions
