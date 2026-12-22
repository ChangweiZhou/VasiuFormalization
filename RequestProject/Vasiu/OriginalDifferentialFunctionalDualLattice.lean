import RequestProject.Vasiu.OriginalOverlapFunctionalDualLattice
import RequestProject.Vasiu.OriginalGlobalFrameScalarSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ORIGINAL differential-overlap functionals are transported by the SAME
supplied global differential, using its proved original restriction square.
No global differential is chosen and no affine differential model replaces it. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

theorem originalDifferentialFunctional_dualLattice (K : Type u) [Field K]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsAffineHom g]
    (hbase : g ≫ p1Struct K = sX) (ω : Γ(sX.kaehler,⊤))
    {ι₀ : Type v} {ι₁ : Type w} [Fintype ι₀] [Fintype ι₁] :
    let W := g ⁻¹ᵁ (U₀ K ⊓ U₁ K)
    letI := sX.sectionsAlgebra W
    letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b₀ : Module.Basis ι₀ (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (b₁ : Module.Basis ι₁ (Polynomial K) Γ(X,g ⁻¹ᵁ U₁ K))
      (L : Γ(sX.kaehler,W) →ₗ[K] K),
      (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U₀ K),
        L (sX.kaehler.presheaf.map (homOfLE (g.preimage_mono
          (show U₀ K ⊓ U₁ K ≤ U₀ K from inf_le_left))).op s) = 0) →
      (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U₁ K),
        L (sX.kaehler.presheaf.map (homOfLE (g.preimage_mono
          (show U₀ K ⊓ U₁ K ≤ U₁ K from inf_le_right))).op s) = 0) →
      ∃ (d : ι₁ ≃ ι₀)
        (e₀ e₁ : Module.Basis ι₀ (LaurentPolynomial K) Γ(X,W)),
        (∀ k, e₀ k = resO (g.preimage_mono inf_le_left) (b₀ k)) ∧
        (∀ k, e₁ k = resO (g.preimage_mono inf_le_right) ((b₁.reindex d) k)) ∧
        ∃ p₀ pInf : ι₀ → Polynomial K,
          (∀ c : Γ(X,W),
            L (c • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
              residuePair (polynomialVector p₀) (e₀.equivFun c)) ∧
          inversePolynomialVector pInf = fun i => -LaurentPolynomial.T (2 : ℤ) *
            ((e₀.toMatrix e₁).transpose.mulVec (polynomialVector p₀)) i := by
  classical
  let W := g ⁻¹ᵁ (U₀ K ⊓ U₁ K)
  letI := sX.sectionsAlgebra W
  letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  dsimp only
  intro b₀ b₁ L hzero hinfty
  let LB : Γ(X,W) →ₗ[K] K := L.comp (originalGlobalFrameScalarSections sX sX.kaehler ω W)
  have h0 : ∀ c : Γ(X,g ⁻¹ᵁ U₀ K), LB (resO (g.preimage_mono inf_le_left) c) = 0 := by
    intro c
    change L (originalGlobalFrameScalarSections sX sX.kaehler ω W
      (resO (g.preimage_mono inf_le_left) c)) = 0
    rw [originalGlobalFrameScalarSections_restrict]
    exact hzero _
  have h1 : ∀ c : Γ(X,g ⁻¹ᵁ U₁ K), LB (resO (g.preimage_mono inf_le_right) c) = 0 := by
    intro c
    change L (originalGlobalFrameScalarSections sX sX.kaehler ω W
      (resO (g.preimage_mono inf_le_right) c)) = 0
    rw [originalGlobalFrameScalarSections_restrict]
    exact hinfty _
  obtain ⟨d,e₀,e₁,he₀,he₁,p₀,pInf,hrep,hdual⟩ :=
    originalOverlapFunctional_dualLattice K sX g hbase b₀ b₁ LB h0 h1
  exact ⟨d,e₀,e₁,he₀,he₁,p₀,pInf,hrep,hdual⟩

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalDifferentialFunctional_dualLattice
