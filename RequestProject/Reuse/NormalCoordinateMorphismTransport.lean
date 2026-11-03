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

def normalCoordinateMorphism (g : P →ₗ[A] P') : C →ₗ[A] C' :=
  e'.symm.toLinearMap.comp (g.comp e.toLinearMap)

def normalCoordinateQMorphism (gq : Q →ₗ[A] Q') : NQ →ₗ[A] NQ' :=
  (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ').symm.toLinearMap.comp
    (gq.comp (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).toLinearMap)

theorem normalCoordinateMorphism_readback (g : P →ₗ[A] P') (v : C) :
    e' (normalCoordinateMorphism A P P' l t l' t' e e' g v) = g (e v) :=
  e'.apply_symm_apply _

theorem normalCoordinateQMorphism_coe (g : P →ₗ[A] P') (gq : Q →ₗ[A] Q')
    (hg : ∀ q : Q, (gq q : P') = g q) (q : NQ) :
    (normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' gq q : C') =
      normalCoordinateMorphism A P P' l t l' t' e e' g q := by
  apply e'.injective
  rw [normalCoordinateMorphism_readback]
  have hh := congrArg (fun z : Q' => (z : P'))
    ((normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ').apply_symm_apply
      (gq ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ) q)))
  exact hh.trans (hg _)

end VasiuICM
