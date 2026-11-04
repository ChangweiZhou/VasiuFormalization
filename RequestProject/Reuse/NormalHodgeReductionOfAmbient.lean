import RequestProject.Reuse.IdealNormalSubmoduleReduction

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT)
  (l' : Type uL2) (t' : Type uT2) (hIJ : Ideal.comap f J = I)

theorem normalHodgeReduction_of_ambient_reduction
    (u : ((l → A) × (t → A)) →ₗ[A] ((l' → A) × (t' → A)))
    (uq : (LinearMap.range (idealNormalInclusion A I l t)) →ₗ[A] (LinearMap.range (idealNormalInclusion A I l' t')))
    (g : ((l → B) × (t → B)) →ₗ[B] ((l' → B) × (t' → B)))
    (gq : (LinearMap.range (idealNormalInclusion B J l t)) →ₗ[B] (LinearMap.range (idealNormalInclusion B J l' t')))
    (hu : ∀ q : LinearMap.range (idealNormalInclusion A I l t), (uq q : ((l' → A) × (t' → A))) = u (q : ((l → A) × (t → A))))
    (hg : ∀ q : LinearMap.range (idealNormalInclusion B J l t), (gq q : ((l' → B) × (t' → B))) = g (q : ((l → B) × (t → B))))
    (hred : ∀ v : ((l → A) × (t → A)), finiteCoordinateReduction A B f l' t' (u v) =
      g (finiteCoordinateReduction A B f l t v))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    idealNormalSubmoduleReduction A B f I J l' t' hIJ (uq q) =
      gq (idealNormalSubmoduleReduction A B f I J l t hIJ q) := by
  apply Subtype.ext
  rw [idealNormalSubmoduleReduction_coe A B f I J l' t' hIJ,
    hu, hg, idealNormalSubmoduleReduction_coe A B f I J l t hIJ]
  exact hred (q : ((l → A) × (t → A)))

end VasiuICM
