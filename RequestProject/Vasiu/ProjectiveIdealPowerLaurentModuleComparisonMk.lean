import RequestProject.Vasiu.ProjectiveThickeningChartsCanonicalModule
import RequestProject.Vasiu.ProjectiveIdealPowerImageChartRestriction
import RequestProject.Vasiu.ProjectiveIdealPowerImageChartScalar
import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalLinear

/-! The actual coefficient-adic quotient of each ORIGINAL projective Laurent
quotient chart is the chart of the produced kernel model of the actual
geometric thickening. No ideal-sum formula or global nonflat H0 base change
is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra globalQuotientModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem exists_projectiveIdealPowerLaurentModuleEquiv_mk (n : ℕ)
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    ∃ E : (ProjectiveIdealLaurentQuotient N R I S hS ⧸
      ((a ^ (n+1)) • (⊤ : Submodule R (ProjectiveIdealLaurentQuotient N R I S hS))))
        ≃ₗ[R] ProjectiveIdealLaurentQuotient N R
          (projectiveIdealPowerKernel N R I a n) S hS,
      ∀ x, E (Submodule.Quotient.mk x) =
        projectiveIdealLaurentInclusionQuotient N R
          (projectiveIdeal_le_powerKernel N R I a n) S hS x := by
  let U := projectiveLaurentAffineOpen N R S hS
  let p := I.subschemeι ≫ polynomialProjectiveStructure N R
  let V : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1,U.2.preimage I.subschemeι⟩
  let g := idealPowerCoefficientStructure a n
  let K := projectiveIdealPowerKernel N R I a n
  letI := p.sectionsAlgebra V.1
  letI := (pullback.fst p g ≫ p).sectionsAlgebra (pullback.fst p g ⁻¹ᵁ V.1)
  letI := (K.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (K.subschemeι ⁻¹ᵁ U.1)
  obtain ⟨eA,heA⟩ :=
    exists_originalAffine_coefficientAdicModule_canonical_sections p V (a^(n+1))
  let eI := projectiveIdealLaurentQuotientSectionsAlgEquiv N R I S hS
  let eK := projectiveIdealLaurentQuotientSectionsAlgEquiv N R K S hS
  let eImage : Γ(K.subscheme,K.subschemeι ⁻¹ᵁ U.1) ≃ₐ[R]
      Γ(pullback p g,pullback.fst p g ⁻¹ᵁ V.1) := by
    refine { projectiveIdealPowerImageChartSectionsEquiv N R I a n U.1 with
      commutes' := ?_ }
    intro r
    letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra
      (projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U.1)
    have hr := (projectiveIdealPowerImageChartSectionsAlgEquiv N R I a n U.1).commutes r
    simpa only [projectiveIdealPowerOriginalStructure_readback] using! hr
  let E := (coefficientAdicQuotientCongr (a^(n+1)) eI.symm.toLinearEquiv).trans
    (eA.trans (eImage.symm.toLinearEquiv.trans eK.toLinearEquiv))
  refine ⟨E,?_⟩
  intro x
  obtain ⟨s,rfl⟩ := eI.surjective x
  have hc := projectiveIdealLaurentInclusionQuotient_sections N R
    (projectiveIdeal_le_powerKernel N R I a n) S hS
    (projectiveIdealPowerInclusion_chart_le N R I a n U.1) s
  change eK ((Scheme.IdealSheafData.inclusion
    (projectiveIdeal_le_powerKernel N R I a n)).appLE _ _ _ s) =
      projectiveIdealLaurentInclusionQuotient N R
        (projectiveIdeal_le_powerKernel N R I a n) S hS (eI s) at hc
  rw [← hc]
  change eK (eImage.symm (eA (Submodule.Quotient.mk (eI.symm (eI s))))) = _
  apply congrArg eK
  apply eImage.injective
  change eImage (eImage.symm (eA (Submodule.Quotient.mk (eI.symm (eI s))))) = _
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.apply_symm_apply,heA]
  have hs := (projectiveIdealPowerImageChartSectionsEquiv_original_restriction
    N R I a n U.1 s).symm
  change (pullback.fst p g).appLE V.1 (pullback.fst p g ⁻¹ᵁ V.1) le_rfl s =
    eImage ((Scheme.IdealSheafData.inclusion
      (projectiveIdeal_le_powerKernel N R I a n)).appLE _ _ _ s) at hs
  rw [Scheme.Hom.appLE_eq_app] at hs
  exact hs

end VasiuICM
#print axioms VasiuICM.exists_projectiveIdealPowerLaurentModuleEquiv_mk
