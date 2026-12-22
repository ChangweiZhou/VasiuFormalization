import RequestProject.Vasiu.OriginalMixedPrincipalCommonCoverStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine stage covers persist under arbitrary SAME coherent extensions:
all denominators are canonically mapped, never chosen again. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

theorem mixedPrincipalStageCertificatesAndCover_extend
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    {K L : Subalgebra R0 R} (hKL : K ≤ L)
    (G : A.FiniteAffineRestrictionMapData M K)
    (h : A.MixedPrincipalStageCertificatesAndCover U σ M K G) :
    A.MixedPrincipalStageCertificatesAndCover U σ M L (G.extend hKL) := by
  letI (k : ι ⊕ (Σ i, σ i)) : Algebra R Γ(A.carrier,(A.mixedStandardPrincipalFamily U σ k).1) :=
    A.hom.sectionsAlgebra (A.mixedStandardPrincipalFamily U σ k).1
  obtain ⟨b,hb,hs,hp,hcover⟩ := h
  let bL (i : ι) (t : σ i) : M.stageRing L (Sum.inl i) := coefficientStageMap hKL (b i t)
  have hread (i : ι) (t : σ i) :
      M.iso (Sum.inl i) (tensorCoefficientMap L (bL i t)) = t.1 := by
    have hh := DFunLike.congr_fun
      (tensorCoefficientMap_comp_coefficientStageMap (B := M.model (Sum.inl i)) hKL) (b i t)
    exact (congrArg (M.iso (Sum.inl i)) hh).trans (hb i t)
  have hspan (i : ι) : Ideal.span (Set.range (bL i)) = ⊤ :=
    finite_unitIdeal_map (b i) (coefficientStageMap hKL).toRingHom (hs i)
  have hcert (j : Σ i, σ i) : PrincipalMapCertificate
      ((G.extend hKL).stageRestriction (A.mixedPrincipalRestrictionIndex U σ j)).toRingHom
      (bL j.1 j.2) :=
    coefficientStageScalarMapExtension_principalCertificate hKL
      (G.map (A.mixedPrincipalRestrictionIndex U σ j)) (b j.1 j.2) (hp j)
  exact ⟨bL,hread,hspan,hcert,
    A.mixedPrincipalStageCoverage_of_certificates U σ M L (G.extend hKL) bL hspan hcert⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalStageCertificatesAndCover_extend
