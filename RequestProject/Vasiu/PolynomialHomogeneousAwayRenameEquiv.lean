import RequestProject.Vasiu.HomogeneousLocalizationGradedEquivReadback
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Rename

/-! Actual coordinate and overlap homogeneous localization reindexing.
All maps are induced by the literal polynomial rename equivalence. -/
noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {τ : Type w} (R : Type u) [CommRing R]

private theorem ringEquiv_powers (e : MvPolynomial σ R ≃+* MvPolynomial τ R)
    (f a : MvPolynomial σ R) :
    a ∈ Submonoid.powers f ↔ e a ∈ Submonoid.powers (e f) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,(map_pow e f n).symm⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,e.injective (by simpa only [map_pow] using! hn)⟩

def polynomialHomogeneousAwayRenameEquiv (e : σ ≃ τ) (f : MvPolynomial σ R) :
    Away (MvPolynomial.homogeneousSubmodule σ R) f ≃+*
      Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.rename e f) :=
  homogeneousLocalizationGradedEquiv
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.homogeneousSubmodule τ R)
    (MvPolynomial.renameEquiv R e).toRingEquiv
    (Submonoid.powers f) (Submonoid.powers (MvPolynomial.rename e f))
    (ringEquiv_powers R (MvPolynomial.renameEquiv R e).toRingEquiv f)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)
    (fun _ _ h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h)

theorem polynomialHomogeneousAwayRenameEquiv_mk (e : σ ≃ τ)
    (f : MvPolynomial σ R) {d : ℕ} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
    (n : ℕ) (a : MvPolynomial σ R)
    (ha : a ∈ MvPolynomial.homogeneousSubmodule σ R (n • d)) :
    polynomialHomogeneousAwayRenameEquiv R e f
      (Away.mk _ hf n a ha) =
    Away.mk _ (MvPolynomial.IsHomogeneous.rename_isHomogeneous hf) n (MvPolynomial.rename e a)
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous ha) := by
  unfold polynomialHomogeneousAwayRenameEquiv Away.mk
  rw [homogeneousLocalizationGradedEquiv_mk]
  apply congrArg HomogeneousLocalization.mk
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_pow (MvPolynomial.rename e) f n

end VasiuICM
#print axioms VasiuICM.polynomialHomogeneousAwayRenameEquiv
#print axioms VasiuICM.polynomialHomogeneousAwayRenameEquiv_mk
