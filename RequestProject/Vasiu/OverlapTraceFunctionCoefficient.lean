import RequestProject.Vasiu.WholeOverlapLaurentBasis
import RequestProject.Vasiu.TargetOverlapDifferentialRestrictionCoefficients
import RequestProject.Vasiu.PushforwardHomSectionNaturality

/-! Actual overlap trace pairing with a fixed ORIGINAL function and form is
linear over the ONE actual Laurent action. This is proved from target-section
linearity and the actual coefficient equivalence, not a pairing assumption. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped BigOperators
namespace VasiuICM.ProjectiveLine

 def overlapTraceFunctionCoefficient (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (f : Γ(X,g ⁻¹ᵁ targetOverlap K)) (w : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K)) :
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    Γ(X,g ⁻¹ᵁ targetOverlap K) →ₗ[LaurentPolynomial K] LaurentPolynomial K := by
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
    Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
  letI : Module Γ(P1Proj K,targetOverlap K) Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K) :=
    Module.compHom _ (g.app (targetOverlap K)).hom
  let τ := pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (targetOverlap K)
  refine { toFun := fun c => targetOverlapDifferentialCoefficient K (τ ((f*c) • w))
           map_add' := ?_
           map_smul' := ?_ }
  · intro c d
    simp only [mul_add, add_smul, map_add]
  · intro r c
    let a : Γ(P1Proj K,targetOverlap K) := (secEquiv₀₁ K).symm r
    have he : (f * (r • c)) • w = a • ((f*c) • w) := by
      change (f * (g.app (targetOverlap K) a * c)) • w =
        g.app (targetOverlap K) a • ((f*c) • w)
      rw [← mul_smul]
      congr 1
      ring
    rw [he, map_smul, targetOverlapDifferentialCoefficient_smul]
    change (secEquiv₀₁ K) ((secEquiv₀₁ K).symm r) * _ = r * _
    rw [RingEquiv.apply_symm_apply]

 theorem overlapTraceFunctionCoefficient_apply (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (f c : Γ(X,g ⁻¹ᵁ targetOverlap K)) (w : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K)) :
    overlapTraceFunctionCoefficient K sX g T f w c =
      targetOverlapDifferentialCoefficient K
        (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (targetOverlap K)
          ((f*c) • w)) := rfl

 theorem overlapTraceFunctionCoefficient_basis_expansion
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (f : Γ(X,g ⁻¹ᵁ targetOverlap K)) (w : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K))
    {ι : Type v} [Fintype ι] :
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ targetOverlap K))
      (c : Γ(X,g ⁻¹ᵁ targetOverlap K)),
      overlapTraceFunctionCoefficient K sX g T f w c =
        ∑ k, e.equivFun c k * overlapTraceFunctionCoefficient K sX g T f w (e k) := by
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  intro e c
  conv_lhs => rw [← e.sum_repr c]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.overlapTraceFunctionCoefficient
#print axioms VasiuICM.ProjectiveLine.overlapTraceFunctionCoefficient_basis_expansion
