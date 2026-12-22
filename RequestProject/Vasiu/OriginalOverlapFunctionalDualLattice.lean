import RequestProject.Vasiu.WholeOverlapTransition
import RequestProject.Vasiu.WholeOverlapLaurentOriginalK
import RequestProject.Vasiu.LaurentDualLattice

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An ORIGINAL K-linear functional annihilating the two literal whole-chart
restriction images has actual polynomial dual-lattice representatives. The
basis transition, inverse matrix, and finite band are all produced internally. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
open scoped Matrix
namespace VasiuICM.ProjectiveLine
open LaurentDuality

theorem originalOverlapFunctional_dualLattice (K : Type u) [Field K]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsAffineHom g]
    (hbase : g ≫ p1Struct K = sX)
    {ι₀ : Type v} {ι₁ : Type w} [Fintype ι₀] [Fintype ι₁] :
    letI := sX.sectionsAlgebra (g ⁻¹ᵁ (U₀ K ⊓ U₁ K))
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b₀ : Module.Basis ι₀ (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (b₁ : Module.Basis ι₁ (Polynomial K) Γ(X,g ⁻¹ᵁ U₁ K))
      (L : Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) →ₗ[K] K),
      (∀ c : Γ(X,g ⁻¹ᵁ U₀ K), L (resO (g.preimage_mono inf_le_left) c) = 0) →
      (∀ c : Γ(X,g ⁻¹ᵁ U₁ K), L (resO (g.preimage_mono inf_le_right) c) = 0) →
      ∃ (d : ι₁ ≃ ι₀)
        (e₀ e₁ : Module.Basis ι₀ (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K))),
        (∀ k, e₀ k = resO (g.preimage_mono inf_le_left) (b₀ k)) ∧
        (∀ k, e₁ k = resO (g.preimage_mono inf_le_right) ((b₁.reindex d) k)) ∧
        ∃ p₀ pInf : ι₀ → Polynomial K,
          (∀ c : Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)),
            L c = residuePair (polynomialVector p₀) (e₀.equivFun c)) ∧
          inversePolynomialVector pInf = fun i => -LaurentPolynomial.T (2 : ℤ) *
            ((e₀.toMatrix e₁).transpose.mulVec (polynomialVector p₀)) i := by
  classical
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ (U₀ K ⊓ U₁ K))
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  letI : IsScalarTower K (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) :=
    wholeOverlapLaurentMap_original_tower K sX g hbase
  intro b₀ b₁ L hzero hinfty
  obtain ⟨d,e₀,e₁,he₀,he₁,hGH,hHG,hcoord₀,hcoord₁⟩ :=
    exists_wholeOverlapTransition K g b₀ b₁
  let E := e₀.equivFun.restrictScalars K
  let ell : (ι₀ → LaurentPolynomial K) →ₗ[K] K := L.comp E.symm.toLinearMap
  have h0 : ∀ p : ι₀ → Polynomial K, ell (polynomialVector p) = 0 := by
    intro p
    have hp := hcoord₀ p
    change E (resO (g.preimage_mono inf_le_left) (b₀.equivFun.symm p)) = polynomialVector p at hp
    change L (E.symm (polynomialVector p)) = 0
    rw [← hp, E.symm_apply_apply]
    exact hzero _
  have h1 : ∀ p : ι₀ → Polynomial K,
      ell ((e₀.toMatrix e₁).mulVec (inversePolynomialVector p)) = 0 := by
    intro p
    have hp := hcoord₁ p
    change E (resO (g.preimage_mono inf_le_right) ((b₁.reindex d).equivFun.symm p)) =
      (e₀.toMatrix e₁).mulVec (inversePolynomialVector p) at hp
    change L (E.symm ((e₀.toMatrix e₁).mulVec (inversePolynomialVector p))) = 0
    rw [← hp, E.symm_apply_apply]
    exact hinfty _
  obtain ⟨p₀,pInf,hrep,hdual⟩ := transition_annihilator_dualLattice
    (e₀.toMatrix e₁) (e₁.toMatrix e₀) hGH ell h0 h1
  refine ⟨d,e₀,e₁,he₀,he₁,p₀,pInf,?_,hdual⟩
  intro c
  rw [hrep]
  change L c = L (E.symm (E c))
  rw [E.symm_apply_apply]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalOverlapFunctional_dualLattice
