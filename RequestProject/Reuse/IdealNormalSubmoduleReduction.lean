import RequestProject.Reuse.IdealNormalSubmoduleOperatorReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)

def idealNormalSubmoduleReduction (hIJ : Ideal.comap f J = I) :
    LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[f] LinearMap.range (idealNormalInclusion B J l t) :=
  ((finiteCoordinateReduction A B f l t).comp (LinearMap.range (idealNormalInclusion A I l t)).subtype).codRestrict
    (LinearMap.range (idealNormalInclusion B J l t)) (by
      intro q
      change (q : (l → A) × (t → A)) ∈
        (LinearMap.range (idealNormalInclusion B J l t)).comap (finiteCoordinateReduction A B f l t)
      rw [idealNormalCoordinate_preimage A B f I J l t hIJ]
      exact q.property)

theorem idealNormalSubmoduleReduction_coe (hIJ : Ideal.comap f J = I)
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    (idealNormalSubmoduleReduction A B f I J l t hIJ q : (l → B) × (t → B)) =
      finiteCoordinateReduction A B f l t (q : (l → A) × (t → A)) := rfl

theorem idealNormalSubmoduleReduction_coordinate (hIJ : Ideal.comap f J = I)
    (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a : A)) (v : (l → A) × (t → I)) :
    idealNormalSubmoduleReduction A B f I J l t hIJ (idealNormalCoordinateEquiv A I l t v) =
      idealNormalCoordinateEquiv B J l t (idealNormalCoordinateReduction A B f I J l t iMap v) := by
  apply Subtype.ext
  exact (idealNormalCoordinateReduction_inclusion A B f I J l t iMap hi v).symm

end VasiuICM
