import RequestProject.Vasiu.WholeOverlapLaurentBasis

/-! Literal restrictions in the localized WHOLE-chart bases. Polynomial
coefficient maps are the actual zero/infinity chart maps, not hypotheses. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

theorem wholeOverlapLaurentMap_zero (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) (p : Polynomial K) :
    resO (g.preimage_mono (show U₀ K ⊓ U₁ K ≤ U₀ K from inf_le_left))
      (chartPolynomialScalar K g 0 1 zero_ne_one_fin2 p) =
      wholeOverlapLaurentMap K g (Polynomial.toLaurent p) := by
  have he : (secEquiv₀₁ K).symm (Polynomial.toLaurent p) =
      resO inf_le_left (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p) := by
    apply (secEquiv₀₁ K).injective
    rw [RingEquiv.apply_symm_apply, secEquiv₀₁_res₀, secEquiv₀_chartPolynomial]
  change resO _ (g.app (U₀ K) _) =
    g.app (U₀ K ⊓ U₁ K) ((secEquiv₀₁ K).symm (Polynomial.toLaurent p))
  rw [he]
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (show U₀ K ⊓ U₁ K ≤ U₀ K from inf_le_left)).op)
    (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p)).symm

theorem wholeOverlapLaurentMap_one (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) (p : Polynomial K) :
    resO (g.preimage_mono (show U₀ K ⊓ U₁ K ≤ U₁ K from inf_le_right))
      (chartPolynomialScalar K g 1 0 one_ne_zero_fin2 p) =
      wholeOverlapLaurentMap K g (LaurentPolynomial.invert (Polynomial.toLaurent p)) := by
  have he : (secEquiv₀₁ K).symm (LaurentPolynomial.invert (Polynomial.toLaurent p)) =
      resO inf_le_right (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p) := by
    apply (secEquiv₀₁ K).injective
    rw [RingEquiv.apply_symm_apply, secEquiv₀₁_res₁, secEquiv₁_chartPolynomial]
  change resO _ (g.app (U₁ K) _) =
    g.app (U₀ K ⊓ U₁ K) ((secEquiv₀₁ K).symm (LaurentPolynomial.invert (Polynomial.toLaurent p)))
  rw [he]
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (show U₀ K ⊓ U₁ K ≤ U₁ K from inf_le_right)).op)
    (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 p)).symm

private theorem basisRestrictionCoordinates
    {P B L C : Type*} [CommRing P] [CommRing B] [CommRing L] [CommRing C]
    [Algebra P B] [Algebra L C] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι P B) (e : Module.Basis ι L C)
    (ρ : B →+* C) (σ : P →+* L)
    (hc : ∀ p, ρ (algebraMap P B p) = algebraMap L C (σ p))
    (he : ∀ k, e k = ρ (b k)) (p : ι → P) :
    e.equivFun (ρ (b.equivFun.symm p)) = fun k => σ (p k) := by
  apply e.equivFun.symm.injective
  rw [e.equivFun.symm_apply_apply, b.equivFun_symm_apply, e.equivFun_symm_apply]
  simp only [map_sum, Algebra.smul_def, map_mul, hc, he]

theorem wholeOverlap_zero_coordinates (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) {ι : Type v} [Fintype ι] :
    letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U₀ K))
      (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K))),
      (∀ k, e k = resO (g.preimage_mono inf_le_left) (b k)) →
      ∀ p : ι → Polynomial K,
        e.equivFun (resO (g.preimage_mono inf_le_left) (b.equivFun.symm p)) =
          fun k => Polynomial.toLaurent (p k) := by
  letI := (chartPolynomialScalar K g 0 1 zero_ne_one_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  intro b e he p
  exact basisRestrictionCoordinates b e (resO (g.preimage_mono inf_le_left))
    Polynomial.toLaurent (wholeOverlapLaurentMap_zero K g) he p

theorem wholeOverlap_one_coordinates (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) {ι : Type v} [Fintype ι] :
    letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
    letI := (wholeOverlapLaurentMap K g).toAlgebra
    ∀ (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ U₁ K))
      (e : Module.Basis ι (LaurentPolynomial K) Γ(X,g ⁻¹ᵁ (U₀ K ⊓ U₁ K))),
      (∀ k, e k = resO (g.preimage_mono inf_le_right) (b k)) →
      ∀ p : ι → Polynomial K,
        e.equivFun (resO (g.preimage_mono inf_le_right) (b.equivFun.symm p)) =
          fun k => LaurentPolynomial.invert (Polynomial.toLaurent (p k)) := by
  letI := (chartPolynomialScalar K g 1 0 one_ne_zero_fin2).toAlgebra
  letI := (wholeOverlapLaurentMap K g).toAlgebra
  intro b e he p
  exact basisRestrictionCoordinates b e (resO (g.preimage_mono inf_le_right))
    (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent)
    (wholeOverlapLaurentMap_one K g) he p

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.wholeOverlap_zero_coordinates
#print axioms VasiuICM.ProjectiveLine.wholeOverlap_one_coordinates
