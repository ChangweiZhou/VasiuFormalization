import RequestProject.Reuse.NormalCoordinateOperatorTransport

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

def normalOriginalMorphism (f : C →ₗ[A] C') : P →ₗ[A] P' :=
  e'.toLinearMap.comp (f.comp e.symm.toLinearMap)

def normalOriginalQMorphism (fq : NQ →ₗ[A] NQ') : Q →ₗ[A] Q' :=
  (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ').toLinearMap.comp
    (fq.comp (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm.toLinearMap)

theorem normalOriginalMorphism_readback (f : C →ₗ[A] C') (v : C) :
    normalOriginalMorphism A P P' l t l' t' e e' f (e v) = e' (f v) := by
  change e' (f (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem normalOriginalQMorphism_readback (fq : NQ →ₗ[A] NQ') (q : NQ) :
    normalOriginalQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fq
      (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q) =
    normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ' (fq q) := by
  change (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ')
    (fq ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm
      ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ) q))) = _
  rw [(normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm_apply_apply]

theorem normalOriginalQMorphism_coe (f : C →ₗ[A] C') (fq : NQ →ₗ[A] NQ')
    (hf : ∀ q : NQ, (fq q : C') = f q) (q : Q) :
    (normalOriginalQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fq q : P') =
      normalOriginalMorphism A P P' l t l' t' e e' f q := by
  obtain ⟨v,rfl⟩ := (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).surjective q
  rw [normalOriginalQMorphism_readback, normalCoordinateSubmoduleEquiv_coe,
    normalCoordinateSubmoduleEquiv_coe, normalOriginalMorphism_readback, hf]

end VasiuICM
