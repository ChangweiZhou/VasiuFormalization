import RequestProject.Vasiu.PolynomialCoordinateRenameEquiv
import RequestProject.Vasiu.PolynomialCoordinateOverlapRatios

/-! Actual fixed-denominator overlap renaming and SAME chart restriction
squares, including the inverse square used by contravariant Spec. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

def polynomialCoordinateOverlapRenameEquiv (e : σ ≃ τ) (i j : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R)
      ((MvPolynomial.X i : MvPolynomial σ R)*MvPolynomial.X j) ≃+*
    Away (MvPolynomial.homogeneousSubmodule τ R)
      ((MvPolynomial.X (e i) : MvPolynomial τ R)*MvPolynomial.X (e j)) :=
  homogeneousLocalizationGradedEquiv
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.homogeneousSubmodule τ R)
    (MvPolynomial.renameEquiv R e).toRingEquiv
    (Submonoid.powers ((MvPolynomial.X i : MvPolynomial σ R)*MvPolynomial.X j))
    (Submonoid.powers ((MvPolynomial.X (e i) : MvPolynomial τ R)*MvPolynomial.X (e j)))
    (by
      intro a
      constructor
      · rintro ⟨n,rfl⟩
        refine ⟨n,?_⟩
        change (MvPolynomial.X (e i)*MvPolynomial.X (e j))^n =
          MvPolynomial.rename e ((MvPolynomial.X i*MvPolynomial.X j)^n)
        simp only [map_pow,map_mul,MvPolynomial.rename_X]
      · rintro ⟨n,hn⟩
        refine ⟨n,(MvPolynomial.renameEquiv R e).injective ?_⟩
        change MvPolynomial.rename e ((MvPolynomial.X i*MvPolynomial.X j)^n) = MvPolynomial.rename e a
        change (MvPolynomial.X (e i)*MvPolynomial.X (e j))^n = MvPolynomial.rename e a at hn
        simpa only [map_pow,map_mul,MvPolynomial.rename_X] using! hn)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateOverlapRenameEquiv
