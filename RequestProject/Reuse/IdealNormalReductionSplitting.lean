import RequestProject.Reuse.IdealNormalSubmoduleReductionSquare

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)

theorem idealNormalSubmoduleReduction_left (hIJ : Ideal.comap f J = I) (v : (l → A) × (t → A)) :
    idealNormalSubmoduleReduction A B f I J l t hIJ (idealNormalLeftLift A I l t v) =
      idealNormalLeftLift B J l t (finiteCoordinateReduction A B f l t v) := by
  apply Subtype.ext
  change finiteCoordinateReduction A B f l t (v.1,0) = (fun i => f (v.1 i),0)
  apply Prod.ext
  · rfl
  · funext j; exact map_zero f

theorem finiteCoordinateReduction_right (v : (l → A) × (t → A)) :
    finiteCoordinateReduction A B f l t (idealNormalRightProjection A l t v) =
      idealNormalRightProjection B l t (finiteCoordinateReduction A B f l t v) := by
  change finiteCoordinateReduction A B f l t (0,v.2) = (0,fun j => f (v.2 j))
  apply Prod.ext
  · funext i; exact map_zero f
  · rfl

end VasiuICM
