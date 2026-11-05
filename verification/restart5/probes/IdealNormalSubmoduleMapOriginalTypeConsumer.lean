import RequestProject.Reuse.IdealNormalSubmoduleMap
noncomputable section
namespace IdealNormalSubmoduleMapConsumer
open VasiuICM
universe uA uB uL uT
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT)

variable (σ : A →+* A) (τ : B →+* B)
  (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)

def consume_idealNormalSubmoduleMap (hIJ : I ≤ Ideal.comap f J) :
    LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[f] LinearMap.range (idealNormalInclusion B J l t) := by
  exact VasiuICM.idealNormalSubmoduleMap A B f I J l t hIJ

theorem consume_idealNormalSubmoduleMap_coe (hIJ : I ≤ Ideal.comap f J)
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    (idealNormalSubmoduleMap A B f I J l t hIJ q : (l → B) × (t → B)) =
      finiteCoordinateReduction A B f l t (q : (l → A) × (t → A)) := by
  exact VasiuICM.idealNormalSubmoduleMap_coe A B f I J l t hIJ q

theorem consume_idealNormalSubmoduleMap_coordinate (hIJ : I ≤ Ideal.comap f J)
    (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a : A)) (v : (l → A) × (t → I)) :
    idealNormalSubmoduleMap A B f I J l t hIJ (idealNormalCoordinateEquiv A I l t v) =
      idealNormalCoordinateEquiv B J l t (idealNormalCoordinateReduction A B f I J l t iMap v) := by
  exact VasiuICM.idealNormalSubmoduleMap_coordinate A B f I J l t hIJ iMap hi v

theorem consume_idealNormalSubmoduleMap_divided [Fintype l] [Fintype t]
    (hIJ : I ≤ Ideal.comap f J) (iMap : I → J)
    (hi : ∀ a : I, (iMap a : B) = f (a:A))
    (hσ : ∀ a, f (σ a) = τ (f a)) (hδ : ∀ a : I, f (δA a) = δB (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    finiteCoordinateReduction A B f l t (idealNormalSubmoduleDivided A I σ δA l t U q) =
      idealNormalSubmoduleDivided B J τ δB l t
        (finiteCoordinateAutomorphismReduction A B f l t U)
        (idealNormalSubmoduleMap A B f I J l t hIJ q) := by
  exact VasiuICM.idealNormalSubmoduleMap_divided A B f I J l t σ τ δA δB hIJ iMap hi hσ hδ U q

end IdealNormalSubmoduleMapConsumer
