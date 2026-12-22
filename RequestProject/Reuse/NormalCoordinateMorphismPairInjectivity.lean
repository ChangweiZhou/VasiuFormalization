import RequestProject.Reuse.NormalCoordinateMorphismSquares

noncomputable section
namespace VasiuICM
universe uA uP uP2 uL uT uL2 uT2
variable (A : Type uA) [CommRing A] (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (I : Ideal A) (l : Type uL) (t : Type uT) (l' : Type uL2) (t' : Type uT2)
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))

theorem normalCoordinateMorphism_injective :
    Function.Injective (normalCoordinateMorphism A P P' l t l' t' e e') := by
  intro g h heq
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun z => e' (z (e.symm v))) heq
  simpa only [normalCoordinateMorphism_readback, LinearEquiv.apply_symm_apply] using! hv

theorem normalCoordinateQMorphism_injective :
    Function.Injective (normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ') := by
  intro g h heq
  apply LinearMap.ext
  intro q
  have hq := congrArg (fun z =>
    (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ')
      (z ((normalCoordinateSubmoduleEquiv A P I l t Q e hQ).symm q))) heq
  simpa only [normalCoordinateQMorphism_readback, LinearEquiv.apply_symm_apply] using! hq

theorem normalCoordinateMorphismPair_injective :
    Function.Injective (fun fg : (P →ₗ[A] P') × (Q →ₗ[A] Q') =>
      (normalCoordinateMorphism A P P' l t l' t' e e' fg.1,
       normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fg.2)) := by
  intro fg gh heq
  apply Prod.ext
  · exact normalCoordinateMorphism_injective A P P' l t l' t' e e' (congrArg Prod.fst heq)
  · exact normalCoordinateQMorphism_injective A P P' I l t l' t' Q Q' e e' hQ hQ' (congrArg Prod.snd heq)

end VasiuICM
