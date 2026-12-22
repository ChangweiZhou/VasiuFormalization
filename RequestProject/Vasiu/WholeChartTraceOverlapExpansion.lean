import RequestProject.Vasiu.OverlapTraceFunctionCoefficient
import RequestProject.Vasiu.OriginalGlobalFrameScalarSections

/-! Extend an actual whole-chart trace formula to EVERY actual overlap
function by the produced localized basis. No overlap formula is an input. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators
namespace VasiuICM.ProjectiveLine

 theorem overlapTraceFunctionCoefficient_restriction
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (ω : Γ(sX.kaehler,⊤)) (U : (P1Proj K).Opens) (h : targetOverlap K ≤ U)
    (f c : Γ(X,g ⁻¹ᵁ U)) :
    overlapTraceFunctionCoefficient K sX g T
      (resO (g.preimage_mono h) f)
      (sX.kaehler.presheaf.map (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω)
      (resO (g.preimage_mono h) c) =
    targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map (homOfLE h).op
        (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T U
          ((f*c) • sX.kaehler.presheaf.map
            (homOfLE (show g ⁻¹ᵁ U ≤ ⊤ from le_top)).op ω))) := by
  rw [overlapTraceFunctionCoefficient_apply]
  have he : (resO (g.preimage_mono h) f * resO (g.preimage_mono h) c) •
      sX.kaehler.presheaf.map (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω =
    sX.kaehler.presheaf.map (homOfLE (g.preimage_mono h)).op
      ((f*c) • sX.kaehler.presheaf.map
        (homOfLE (show g ⁻¹ᵁ U ≤ ⊤ from le_top)).op ω) := by
    have hn := originalGlobalFrameScalarSections_restrict sX sX.kaehler ω
      (g.preimage_mono h) (f*c)
    change resO (g.preimage_mono h) (f*c) •
      (show Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K) from
        sX.kaehler.presheaf.map (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) = _ at hn
    simpa only [map_mul] using! hn
  rw [he, ← pushforwardHomSectionMap_restrict]

 theorem wholeChart_trace_overlap_expansion
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (ω : Γ(sX.kaehler,⊤)) (i j : Fin 2) (hij : i ≠ j)
    (h : targetOverlap K ≤ Proj.basicOpen (P1Grading K) (Xc i))
    {ι : Type v} [Fintype ι] :
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U))
      (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ targetOverlap K))
      (he : ∀ k, e k = resO (g.preimage_mono h) (b k))
      (p : ι → Polynomial K) (f : Γ(X,g ⁻¹ᵁ U)),
      (∀ k, pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T U
        ((f*b k) • sX.kaehler.presheaf.map
          (homOfLE (show g ⁻¹ᵁ U ≤ ⊤ from le_top)).op ω) =
        chartPolynomialRingEquiv K i j hij (p k) • chartDifferentialGenerator K i j hij) →
      ∀ c : Γ(X,g ⁻¹ᵁ targetOverlap K),
      overlapTraceFunctionCoefficient K sX g T
        (resO (g.preimage_mono h) f)
        (sX.kaehler.presheaf.map (homOfLE (show g ⁻¹ᵁ targetOverlap K ≤ ⊤ from le_top)).op ω) c =
      ∑ k, e.equivFun c k * targetOverlapDifferentialCoefficient K
        ((p1Struct K).kaehler.presheaf.map (homOfLE h).op
          (chartPolynomialRingEquiv K i j hij (p k) • chartDifferentialGenerator K i j hij)) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  dsimp only
  intro b e he p f hf c
  rw [overlapTraceFunctionCoefficient_basis_expansion K sX g T _ _ e c]
  apply Finset.sum_congr rfl
  intro k hk
  rw [he k, overlapTraceFunctionCoefficient_restriction, hf k]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.overlapTraceFunctionCoefficient_restriction
#print axioms VasiuICM.ProjectiveLine.wholeChart_trace_overlap_expansion
