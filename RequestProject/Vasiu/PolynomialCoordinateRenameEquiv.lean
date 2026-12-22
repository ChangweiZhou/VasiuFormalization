import RequestProject.Vasiu.PolynomialHomogeneousAwayRenameEquiv
import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration

/-! Actual renamed coordinate charts, with fixed literal denominators on
both sides; no equality cast is required in subsequent scheme maps. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

def polynomialCoordinateRenameEquiv (e : σ ≃ τ) (j : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j) ≃+*
      Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X (e j)) :=
  homogeneousLocalizationGradedEquiv
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.homogeneousSubmodule τ R)
    (MvPolynomial.renameEquiv R e).toRingEquiv
    (Submonoid.powers (MvPolynomial.X j)) (Submonoid.powers (MvPolynomial.X (e j)))
    (by
      intro a
      constructor
      · rintro ⟨n,rfl⟩
        refine ⟨n,?_⟩
        change MvPolynomial.X (e j)^n = MvPolynomial.rename e ((MvPolynomial.X j)^n)
        simp only [map_pow,MvPolynomial.rename_X]
      · rintro ⟨n,hn⟩
        refine ⟨n,(MvPolynomial.renameEquiv R e).injective ?_⟩
        change MvPolynomial.rename e ((MvPolynomial.X j)^n) = MvPolynomial.rename e a
        change MvPolynomial.X (e j)^n = MvPolynomial.rename e a at hn
        simpa only [map_pow,MvPolynomial.rename_X] using! hn)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)

theorem polynomialCoordinateRenameEquiv_ratio (e : σ ≃ τ) (j k : σ) :
    polynomialCoordinateRenameEquiv R e j (polynomialCoordinateAwayRatio j k) =
      polynomialCoordinateAwayRatio (e j) (e k) := by
  unfold polynomialCoordinateRenameEquiv polynomialCoordinateAwayRatio Away.mk
  rw [homogeneousLocalizationGradedEquiv_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact MvPolynomial.rename_X e k
  · change MvPolynomial.rename e ((MvPolynomial.X j)^1) = MvPolynomial.X (e j)^1
    simp only [map_pow,MvPolynomial.rename_X]

theorem polynomialCoordinateRenameEquiv_constants (e : σ ≃ τ) (j : σ) (r : R) :
    polynomialCoordinateRenameEquiv R e j (polynomialCoordinateAwayConstants (R := R) j r) =
      polynomialCoordinateAwayConstants (R := R) (e j) r := by
  unfold polynomialCoordinateRenameEquiv polynomialCoordinateAwayConstants fromZeroRingHom
  dsimp only [RingHom.comp_apply,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [homogeneousLocalizationGradedEquiv_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact MvPolynomial.rename_C e r
  · exact map_one (MvPolynomial.rename e)

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateRenameEquiv_ratio
#print axioms VasiuICM.polynomialCoordinateRenameEquiv_constants
