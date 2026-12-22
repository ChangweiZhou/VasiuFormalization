import RequestProject.Vasiu.OriginalMixedPrincipalStageCoverage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! One actual common coefficient stage retains original denominator
readbacks, source unit ideals, SAME piece maps, and genuine stage covers. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

def MixedPrincipalStageCertificatesAndCover
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (K : Subalgebra R0 R) (G : A.FiniteAffineRestrictionMapData M K) : Prop :=
  ∃ b : ∀ i, σ i → M.stageRing K (Sum.inl i),
    (∀ i t, M.iso (Sum.inl i) (tensorCoefficientMap K (b i t)) = t.1) ∧
    (∀ i, Ideal.span (Set.range (b i)) = ⊤) ∧
    (∀ j : Σ i, σ i, PrincipalMapCertificate
      (G.stageRestriction (A.mixedPrincipalRestrictionIndex U σ j)).toRingHom (b j.1 j.2)) ∧
    A.MixedPrincipalStageCoverage U σ M K G

 theorem mixedPrincipalRestrictions_common_cover_stage
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (D : Subalgebra R0 R) (hD : D.FG) (F : A.FiniteAffineRestrictionMapData M D)
    (hσ : ∀ i, Ideal.span (σ i : Set Γ(A.carrier,(U i).1)) = ⊤) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∃ (K : Subalgebra R0 R) (hEK : E ≤ K), K.FG ∧
        A.MixedPrincipalStageCertificatesAndCover U σ M K ((F.extend hDE).extend hEK) := by
  letI (k : ι ⊕ (Σ i, σ i)) : Algebra R Γ(A.carrier,(A.mixedStandardPrincipalFamily U σ k).1) :=
    A.hom.sectionsAlgebra (A.mixedStandardPrincipalFamily U σ k).1
  obtain ⟨E,hDE,hE,b,hb,hspan⟩ := A.mixedFamily_shared_cover_denominators U σ M D hD hσ
  obtain ⟨K,hEK,hK,hcert⟩ := A.mixedPrincipalRestrictions_common_certificates
    U σ M E hE (F.extend hDE) b hb
  let bK (i : ι) (t : σ i) : M.stageRing K (Sum.inl i) := coefficientStageMap hEK (b i t)
  have hread (i : ι) (t : σ i) :
      M.iso (Sum.inl i) (tensorCoefficientMap K (bK i t)) = t.1 := by
    have hh := DFunLike.congr_fun
      (tensorCoefficientMap_comp_coefficientStageMap (B := M.model (Sum.inl i)) hEK) (b i t)
    exact (congrArg (M.iso (Sum.inl i)) hh).trans (hb i t)
  have hspanK (i : ι) : Ideal.span (Set.range (bK i)) = ⊤ :=
    finite_unitIdeal_map (b i) (coefficientStageMap hEK).toRingHom (hspan i)
  refine ⟨E,hDE,hE,K,hEK,hK,bK,hread,hspanK,hcert,?_⟩
  exact A.mixedPrincipalStageCoverage_of_certificates U σ M K
    ((F.extend hDE).extend hEK) bK hspanK hcert

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalRestrictions_common_cover_stage
