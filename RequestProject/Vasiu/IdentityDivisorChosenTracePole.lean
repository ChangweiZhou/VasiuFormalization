import RequestProject.Vasiu.IdentityDivisorOverlapPole
import RequestProject.Vasiu.ChosenDifferentialTraceChart
import RequestProject.Vasiu.ChartDifferentialPolynomialCoefficient

/-! Actual chosen trace pole extraction, with the produced polynomial pinned
exactly to the native polynomial coefficient of the regular whole-chart trace.
SAME divisor lift, coordinate numerator, global ω, and overlap coefficient f. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K]
    (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom]
    [IsIntegral A.carrier]

theorem identityDivisor_chosenTrace_overlap_pole
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom)
    (s : Spec (.of K)) (hs : g (A.one s) = origin K)
    (n : ℕ) (hn : 0 < n) (ω : Γ(A.hom.kaehler,⊤))
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (eB : letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
      Module.Basis ι (Polynomial K) Γ(A.carrier,g ⁻¹ᵁ U₀ K)) :
    letI := p1_isIntegral K
    letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    let T := parameterMapDifferentialSheafTrace K A.hom g hg hsep
    let W := g ⁻¹ᵁ U₀ K
    let O := g ⁻¹ᵁ targetOverlap K
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
    ∀ hb : b ∈ A.one.ker.ideal ⟨W,hW⟩,
    ∀ a : Γ(A.identityDivisorModule n,W),
    let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
    let wW := A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω
    let wO := A.hom.kaehler.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op ω
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    ∃ f : Γ(A.carrier,O),
      (A.identityDivisorModule n).presheaf.map
        (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op a =
        f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O)) ∧
      targetOverlapResidue K
        (pushforwardHomSectionMap g A.hom.kaehler (p1Struct K).kaehler T
          (targetOverlap K) (f • wO)) =
        (KaehlerDifferential.polynomialEquiv K
          (actualChartDifferentialTrace K A.hom g hg 0 1 zero_ne_one_fin2 eB
            (c • wW))).coeff (n-1) := by
  letI := p1_isIntegral K
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  let T := parameterMapDifferentialSheafTrace K A.hom g hg hsep
  let W := g ⁻¹ᵁ U₀ K
  let O := g ⁻¹ᵁ targetOverlap K
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
  dsimp only
  intro hb a
  let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
  let wW := A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω
  let wO := A.hom.kaehler.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op ω
  obtain ⟨f,p,hf,hp,hres⟩ := A.identityDivisor_overlap_pole g s hs T n hn ω hb a
  have hchart := parameterMapDifferentialSheafTrace_chart K A.hom g hg
    0 1 zero_ne_one_fin2 eB hsep (c • wW)
  have heq : p = KaehlerDifferential.polynomialEquiv K
      (actualChartDifferentialTrace K A.hom g hg 0 1 zero_ne_one_fin2 eB (c • wW)) := by
    calc
      p = chartDifferentialPolynomialCoefficient K 0 1 zero_ne_one_fin2
          (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p •
            chartDifferentialGenerator K 0 1 zero_ne_one_fin2) :=
        (chartDifferentialPolynomialCoefficient_form K 0 1 zero_ne_one_fin2 p).symm
      _ = chartDifferentialPolynomialCoefficient K 0 1 zero_ne_one_fin2
          (pushforwardHomSectionMap g A.hom.kaehler (p1Struct K).kaehler T (U₀ K) (c • wW)) :=
        congrArg (chartDifferentialPolynomialCoefficient K 0 1 zero_ne_one_fin2) hp.symm
      _ = chartDifferentialPolynomialCoefficient K 0 1 zero_ne_one_fin2
          (actualChartDifferentialTraceSections K A.hom g hg 0 1 zero_ne_one_fin2 eB (c • wW)) :=
        congrArg (chartDifferentialPolynomialCoefficient K 0 1 zero_ne_one_fin2) hchart
      _ = _ := chartDifferentialPolynomialCoefficient_actualTrace K A.hom g hg
        0 1 zero_ne_one_fin2 eB (c • wW)
  rw [heq] at hres
  exact ⟨f,hf,hres⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_chosenTrace_overlap_pole
