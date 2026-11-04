import RequestProject.Reuse.NormalCoordinateMorphismPairInjectivity

noncomputable section
namespace VasiuICM
universe uA uP uP2 uL uT uL2 uT2
variable (A : Type*) [CommRing A] (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (I : Ideal A) (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))

example :
    Function.Injective (normalCoordinateMorphism A P P' l t l' t' e e') :=
  normalCoordinateMorphism_injective A P P' l t l' t' e e'

example :
    Function.Injective (normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ') :=
  normalCoordinateQMorphism_injective A P P' I l t l' t' Q Q' e e' hQ hQ'

example :
    Function.Injective (fun fg : (P →ₗ[A] P') × (Q →ₗ[A] Q') =>
      (normalCoordinateMorphism A P P' l t l' t' e e' fg.1,
       normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fg.2)) :=
  normalCoordinateMorphismPair_injective A P P' I l t l' t' Q Q' e e' hQ hQ'

end VasiuICM
