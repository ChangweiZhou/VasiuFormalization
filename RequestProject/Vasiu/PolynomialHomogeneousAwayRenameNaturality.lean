import RequestProject.Vasiu.PolynomialHomogeneousAwayRenameEquiv

/-! Literal rename compatibility with the SAME homogeneous overlap maps. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

theorem polynomialHomogeneousAwayRenameEquiv_awayMap
    (e : σ ≃ τ) (f g : MvPolynomial σ R) {m n : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R m)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule σ R n)
    (z : Away (MvPolynomial.homogeneousSubmodule σ R) f) :
    polynomialHomogeneousAwayRenameEquiv R e (f*g)
      (awayMap _ hg (rfl : f*g = f*g) z) =
    awayMap _ (MvPolynomial.IsHomogeneous.rename_isHomogeneous hg)
      (map_mul (MvPolynomial.rename e) f g)
      (polynomialHomogeneousAwayRenameEquiv R e f z) := by
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective _ hf z
  rw [awayMap_mk,polynomialHomogeneousAwayRenameEquiv_mk,
    polynomialHomogeneousAwayRenameEquiv_mk,awayMap_mk]
  congr 1
  exact map_mul (MvPolynomial.rename e) a (g^k) |>.trans
    (congrArg (fun b => MvPolynomial.rename e a * b) (map_pow (MvPolynomial.rename e) g k))

end VasiuICM
#print axioms VasiuICM.polynomialHomogeneousAwayRenameEquiv_awayMap
