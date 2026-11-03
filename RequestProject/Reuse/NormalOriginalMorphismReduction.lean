import RequestProject.Reuse.NormalCoordinateMorphismTransport
import RequestProject.Reuse.NormalCoordinateOriginalReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (l t l' t' : Type*) (P P' : Type*)
  [AddCommGroup P] [Module B P] [AddCommGroup P'] [Module B P']
  (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (e' : ((l' → B) × (t' → B)) ≃ₗ[B] P')

theorem normalOriginalMorphismReduction_iff
    (f : ((l → A) × (t → A)) →ₗ[A] ((l' → A) × (t' → A))) (g : P →ₗ[B] P') :
    (∀ v, finiteCoordinateReduction A B r l' t' (f v) =
      normalCoordinateMorphism B P P' l t l' t' e e' g (finiteCoordinateReduction A B r l t v)) ↔
    (∀ v, normalCoordinateOriginalReduction A B r l' t' P' e' (f v) =
      g (normalCoordinateOriginalReduction A B r l t P e v)) := by
  constructor
  · intro h v
    exact (congrArg e' (h v)).trans
      (normalCoordinateMorphism_readback B P P' l t l' t' e e' g _)
  · intro h v
    apply e'.injective
    exact (h v).trans (normalCoordinateMorphism_readback B P P' l t l' t' e e' g _).symm

end VasiuICM
