import RequestProject.Vasiu.WholeOverlapRestrictionCoordinates
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Basis

/-! SAME-index actual overlap bases and their literal inverse transition
matrices. Equal ranks and polynomial-lattice restriction formulas are derived
from localization, never supplied as gluing data. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

theorem exists_wholeOverlapTransition (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) [IsAffineHom g]
    {ι₀ : Type v} {ι₁ : Type w} [Fintype ι₀] [Fintype ι₁] :
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b₀ : Module.Basis ι₀ (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (b₁ : Module.Basis ι₁ (Polynomial K) Γ(X,g ⁻¹ᵁ U₁ K)),
      ∃ (d : ι₁ ≃ ι₀)
        (e₀ e₁ : Module.Basis ι₀ (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K))),
        (∀ k, e₀ k = resO (g.preimage_mono inf_le_left) (b₀ k)) ∧
        (∀ k, e₁ k = resO (g.preimage_mono inf_le_right) ((b₁.reindex d) k)) ∧
        (letI := Classical.decEq ι₀
         let G := e₀.toMatrix e₁
         let H := e₁.toMatrix e₀
         G * H = 1 ∧ H * G = 1 ∧
         (∀ p : ι₀ → Polynomial K,
           e₀.equivFun (resO (g.preimage_mono inf_le_left) (b₀.equivFun.symm p)) =
             fun k => Polynomial.toLaurent (p k)) ∧
         (∀ p : ι₀ → Polynomial K,
           e₀.equivFun (resO (g.preimage_mono inf_le_right) ((b₁.reindex d).equivFun.symm p)) =
             G.mulVec (fun k => LaurentPolynomial.invert (Polynomial.toLaurent (p k))))) := by
  classical
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  intro b₀ b₁
  obtain ⟨e₀,he₀⟩ := exists_wholeOverlapLaurentBasis K g 0 1 zero_ne_one_fin2 rfl b₀
  obtain ⟨e₁,he₁⟩ := exists_wholeOverlapLaurentBasis K g 1 0 one_ne_zero_fin2
    (inf_comm (U₀ K) (U₁ K)) b₁
  let d : ι₁ ≃ ι₀ := e₁.indexEquiv e₀
  have he₁' : ∀ k, (e₁.reindex d) k =
      resO (g.preimage_mono (show U₀ K ⊓ U₁ K ≤ U₁ K from inf_le_right))
        ((b₁.reindex d) k) := by
    intro k
    simpa only [Module.Basis.reindex_apply] using! he₁ (d.symm k)
  refine ⟨d,e₀,e₁.reindex d,he₀,he₁',?_,?_,?_,?_⟩
  · exact e₀.toMatrix_mul_toMatrix_flip (e₁.reindex d)
  · exact (e₁.reindex d).toMatrix_mul_toMatrix_flip e₀
  · exact wholeOverlap_zero_coordinates K g b₀ e₀ he₀
  · intro p
    have hp := wholeOverlap_one_coordinates K g (b₁.reindex d) (e₁.reindex d) he₁' p
    have hm := Module.Basis.toMatrix_mulVec_repr (b := e₁.reindex d) (b' := e₀)
      (resO (g.preimage_mono (show U₀ K ⊓ U₁ K ≤ U₁ K from inf_le_right))
        ((b₁.reindex d).equivFun.symm p))
    change (e₀.toMatrix (e₁.reindex d)).mulVec
      ((e₁.reindex d).equivFun _) = e₀.equivFun _ at hm
    rw [hp] at hm
    exact hm.symm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_wholeOverlapTransition
