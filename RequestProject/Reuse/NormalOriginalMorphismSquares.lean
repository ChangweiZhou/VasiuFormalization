import RequestProject.Reuse.NormalOriginalMorphismTransport
import RequestProject.Reuse.NormalOriginalSourceReduction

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

theorem normalOriginalMorphism_divided_square (σ : A →+* A)
    (D0 : NQ →ₛₗ[σ] C) (D0' : NQ' →ₛₗ[σ] C')
    (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
    (heD : ∀ q, e (D0 q) = D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
    (heD' : ∀ q, e' (D0' q) = D' (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ' q))
    (f : C →ₗ[A] C') (fq : NQ →ₗ[A] NQ')
    (hf : ∀ q, f (D0 q) = D0' (fq q)) (q : Q) :
    normalOriginalMorphism A P P' l t l' t' e e' f (D q) =
      D' (normalOriginalQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fq q) := by
  obtain ⟨v,rfl⟩ := (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).surjective q
  rw [← heD, normalOriginalMorphism_readback, hf, heD', normalOriginalQMorphism_readback]

theorem normalOriginalMorphism_frobenius_square (σ : A →+* A)
    (F0 : C →ₛₗ[σ] C) (F0' : C' →ₛₗ[σ] C')
    (F : P →ₛₗ[σ] P) (F' : P' →ₛₗ[σ] P')
    (heF : ∀ v, e (F0 v) = F (e v)) (heF' : ∀ v, e' (F0' v) = F' (e' v))
    (f : C →ₗ[A] C') (hf : ∀ v, f (F0 v) = F0' (f v)) (v : P) :
    normalOriginalMorphism A P P' l t l' t' e e' f (F v) =
      F' (normalOriginalMorphism A P P' l t l' t' e e' f v) := by
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [← heF, normalOriginalMorphism_readback, hf, heF', normalOriginalMorphism_readback]

theorem normalOriginalMorphism_reduction_square
    (B : Type*) [CommRing B] (r : A →+* B)
    (f : C →ₗ[A] C') (g : ((l → B) × (t → B)) →ₗ[B] ((l' → B) × (t' → B)))
    (hr : ∀ v, finiteCoordinateReduction A B r l' t' (f v) = g (finiteCoordinateReduction A B r l t v))
    (v : P) :
    normalOriginalSourceReduction A B r l' t' P' e'
      (normalOriginalMorphism A P P' l t l' t' e e' f v) =
    g (normalOriginalSourceReduction A B r l t P e v) := by
  change finiteCoordinateReduction A B r l' t' (e'.symm (e' (f (e.symm v)))) = _
  rw [e'.symm_apply_apply]
  exact hr (e.symm v)

end VasiuICM
