import RequestProject.Vasiu.ProjectiveThickeningChartsCanonicalModule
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

theorem exists_projectiveIdealPowerLaurentModuleEquiv (n : ℕ)
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    Nonempty ((ProjectiveIdealLaurentQuotient N R I S hS ⧸
      ((a ^ (n+1)) • (⊤ : Submodule R (ProjectiveIdealLaurentQuotient N R I S hS))))
        ≃ₗ[R] ProjectiveIdealLaurentQuotient N R
          (projectiveIdealPowerKernel N R I a n) S hS) := by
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
    simpa only [projectiveIdealPowerOriginalStructure_readback] using!
      projectiveIdealPowerImageChartSectionsAlgEquiv N R I a n U.1
  exact ⟨(coefficientAdicQuotientCongr (a^(n+1)) eI.symm.toLinearEquiv).trans
    (eA.trans (eImage.symm.toLinearEquiv.trans eK.toLinearEquiv))⟩

end VasiuICM
#print axioms VasiuICM.exists_projectiveIdealPowerLaurentModuleEquiv
