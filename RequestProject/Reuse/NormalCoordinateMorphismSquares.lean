import RequestProject.Reuse.NormalCoordinateMorphismTransport

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (P P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (I : Ideal A) (l t l' t' : Type*)
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
local notation "C" => ((l → A) × (t → A))
local notation "C'" => ((l' → A) × (t' → A))
local notation "NQ" => LinearMap.range (idealNormalInclusion A I l t)
local notation "NQ'" => LinearMap.range (idealNormalInclusion A I l' t')

theorem normalCoordinateQMorphism_readback (gq : Q →ₗ[A] Q') (q : NQ) :
    (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ')
      (normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' gq q) =
    gq ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ) q) :=
  (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ').apply_symm_apply _

theorem normalCoordinateMorphism_divided_square (σ : A →+* A)
    (D0 : NQ →ₛₗ[σ] C) (D0' : NQ' →ₛₗ[σ] C')
    (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
    (hD : ∀ q, e (D0 q) = D ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ) q))
    (hD' : ∀ q, e' (D0' q) = D' ((normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ') q))
    (g : P →ₗ[A] P') (gq : Q →ₗ[A] Q')
    (hgD : ∀ q, g (D q) = D' (gq q)) (q : NQ) :
    normalCoordinateMorphism A P P' l t l' t' e e' g (D0 q) =
      D0' (normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' gq q) := by
  apply e'.injective
  rw [normalCoordinateMorphism_readback, hD, hgD, hD', normalCoordinateQMorphism_readback]

theorem normalCoordinateMorphism_frobenius_square (σ : A →+* A)
    (F0 : C →ₛₗ[σ] C) (F0' : C' →ₛₗ[σ] C')
    (F : P →ₛₗ[σ] P) (F' : P' →ₛₗ[σ] P')
    (hF : ∀ v, e (F0 v) = F (e v)) (hF' : ∀ v, e' (F0' v) = F' (e' v))
    (g : P →ₗ[A] P') (hgF : ∀ v, g (F v) = F' (g v)) (v : C) :
    normalCoordinateMorphism A P P' l t l' t' e e' g (F0 v) =
      F0' (normalCoordinateMorphism A P P' l t l' t' e e' g v) := by
  apply e'.injective
  rw [normalCoordinateMorphism_readback, hF, hgF, hF', normalCoordinateMorphism_readback]

end VasiuICM
