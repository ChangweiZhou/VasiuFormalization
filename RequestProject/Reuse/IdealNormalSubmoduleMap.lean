import RequestProject.Reuse.IdealNormalCanonicalReductionSquares

noncomputable section
namespace VasiuICM
universe uA uB uL uT
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT)

def idealNormalSubmoduleMap (hIJ : I ≤ Ideal.comap f J) :
    LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[f] LinearMap.range (idealNormalInclusion B J l t) :=
  ((finiteCoordinateReduction A B f l t).comp (LinearMap.range (idealNormalInclusion A I l t)).subtype).codRestrict
    (LinearMap.range (idealNormalInclusion B J l t)) (by
      intro q
      apply (idealNormalInclusion_mem_iff B J l t _).mpr
      intro j
      exact hIJ ((idealNormalInclusion_mem_iff A I l t _).mp q.property j))

theorem idealNormalSubmoduleMap_coe (hIJ : I ≤ Ideal.comap f J)
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    (idealNormalSubmoduleMap A B f I J l t hIJ q : (l → B) × (t → B)) =
      finiteCoordinateReduction A B f l t (q : (l → A) × (t → A)) := rfl

theorem idealNormalSubmoduleMap_coordinate (hIJ : I ≤ Ideal.comap f J)
    (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a : A)) (v : (l → A) × (t → I)) :
    idealNormalSubmoduleMap A B f I J l t hIJ (idealNormalCoordinateEquiv A I l t v) =
      idealNormalCoordinateEquiv B J l t (idealNormalCoordinateReduction A B f I J l t iMap v) := by
  apply Subtype.ext
  exact (idealNormalCoordinateReduction_inclusion A B f I J l t iMap hi v).symm

variable (σ : A →+* A) (τ : B →+* B)
  (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)

theorem idealNormalSubmoduleMap_divided [Fintype l] [Fintype t]
    (hIJ : I ≤ Ideal.comap f J) (iMap : I → J)
    (hi : ∀ a : I, (iMap a : B) = f (a:A))
    (hσ : ∀ a, f (σ a) = τ (f a)) (hδ : ∀ a : I, f (δA a) = δB (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    finiteCoordinateReduction A B f l t (idealNormalSubmoduleDivided A I σ δA l t U q) =
      idealNormalSubmoduleDivided B J τ δB l t
        (finiteCoordinateAutomorphismReduction A B f l t U)
        (idealNormalSubmoduleMap A B f I J l t hIJ q) := by
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A I l t).surjective q
  rw [idealNormalSubmoduleMap_coordinate A B f I J l t hIJ iMap hi]
  exact idealNormalSubmoduleDivided_reduction A B f I J σ τ δA δB l t iMap hσ hδ
    U (finiteCoordinateAutomorphismReduction A B f l t U)
    (finiteCoordinateAutomorphismReduction_readback A B f l t U) v

end VasiuICM
