import RequestProject.Vasiu.WholeOverlapSectionBasis

/-! Both chart bases use ONE Laurent action on the WHOLE inverse image of
the actual target overlap. Their vectors are literal restrictions. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

def wholeOverlapLaurentMap (K : Type u) [Field K] {X : Scheme.{u}}
    (g : X ⟶ P1Proj K) : LaurentPolynomial K →+* Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)) :=
  (g.app (U₀ K ⊓ U₁ K)).hom.comp (secEquiv₀₁ K).symm.toRingHom

theorem exists_wholeOverlapLaurentBasis (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) [IsAffineHom g]
    (i j : Fin 2) (hij : i ≠ j)
    (hO : U₀ K ⊓ U₁ K = Proj.basicOpen (P1Grading K) (Xc i) ⊓
      Proj.basicOpen (P1Grading K) (Xc j)) :
    let Ui := Proj.basicOpen (P1Grading K) (Xc i)
    let h : U₀ K ⊓ U₁ K ≤ Ui := hO.trans_le inf_le_left
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ {ι : Type v} (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ Ui)),
      ∃ e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K)),
        ∀ k, e k = resO (g.preimage_mono h) (b k) := by
  let Ui := Proj.basicOpen (P1Grading K) (Xc i)
  let h : U₀ K ⊓ U₁ K ≤ Ui := hO.trans_le inf_le_left
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  dsimp only
  intro ι b
  letI := (g.app (U₀ K ⊓ U₁ K)).hom.toAlgebra
  obtain ⟨e,he⟩ := exists_wholeOverlapSectionBasis K g i j hij (U₀ K ⊓ U₁ K) hO b
  refine ⟨e.mapCoeffs (secEquiv₀₁ K) ?_, ?_⟩
  · intro c x
    change g.app (U₀ K ⊓ U₁ K) ((secEquiv₀₁ K).symm ((secEquiv₀₁ K) c)) * x =
      g.app (U₀ K ⊓ U₁ K) c * x
    rw [RingEquiv.symm_apply_apply]
  · intro k
    rw [Module.Basis.mapCoeffs_apply]
    exact he k

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_wholeOverlapLaurentBasis
