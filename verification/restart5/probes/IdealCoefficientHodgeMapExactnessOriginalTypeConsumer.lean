import RequestProject.Reuse.IdealCoefficientHodgeMapExactness
set_option pp.universes true
noncomputable section
namespace IdealCoefficientHodgeMapExactnessOriginalConsumer
open VasiuICM
universe uS uT ul ut
variable (S : Type uS) (T : Type uT) [CommRing S] [CommRing T]
  (g : S →+* T) (K J : Ideal S) (KT JT : Ideal T)
  (hK : K ≤ Ideal.comap g KT) (hJ : J ≤ Ideal.comap g JT)
  (l : Type ul) (t : Type ut)

def consume_idealCoefficientHodgeMap :
    ((l → K) × (t → ↥(K ⊓ J))) →ₛₗ[g] ((l → KT) × (t → ↥(KT ⊓ JT))) :=
  VasiuICM.idealCoefficientHodgeMap S T g K J KT JT hK hJ l t

theorem consume_idealCoefficientHodgeMap_fst (x : (l → K) × (t → ↥(K ⊓ J))) (a : l) :
    ((idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x).1 a : T) =
      g (x.1 a) :=
  VasiuICM.idealCoefficientHodgeMap_fst S T g K J KT JT hK hJ l t x a

theorem consume_idealCoefficientHodgeMap_snd (x : (l → K) × (t → ↥(K ⊓ J))) (b : t) :
    ((idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x).2 b : T) =
      g (x.2 b) :=
  VasiuICM.idealCoefficientHodgeMap_snd S T g K J KT JT hK hJ l t x b

theorem consume_idealCoefficientHodgeMap_surjective
    (hKlift : ∀ y : KT, ∃ x : K, g x = (y : T))
    (hKJlift : ∀ y : ↥(KT ⊓ JT), ∃ x : ↥(K ⊓ J), g x = (y : T)) :
    Function.Surjective (idealCoefficientHodgeMap S T g K J KT JT hK hJ l t) :=
  VasiuICM.idealCoefficientHodgeMap_surjective S T g K J KT JT hK hJ l t hKlift hKJlift

theorem consume_idealCoefficientHodgeMap_kernel_iff
    (x : (l → K) × (t → ↥(K ⊓ J))) :
    idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x = 0 ↔
      (∀ a : l, (x.1 a : S) ∈ RingHom.ker g) ∧
      (∀ b : t, (x.2 b : S) ∈ RingHom.ker g) :=
  VasiuICM.idealCoefficientHodgeMap_kernel_iff S T g K J KT JT hK hJ l t x

end IdealCoefficientHodgeMapExactnessOriginalConsumer
