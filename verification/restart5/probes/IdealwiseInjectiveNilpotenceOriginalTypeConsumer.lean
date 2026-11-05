import RequestProject.Reuse.IdealwiseInjectiveNilpotence
namespace VasiuICM
namespace IdealwiseInjectiveNilpotenceOriginalConsumer
universe uA uB
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B)
  (hmap : Ideal.map f J ≤ K) (hf : Set.InjOn f (J : Set A))

include hmap hf in
theorem ideal_pow_eq_bot_of_injOn_originalType (d : ℕ) (hd : 0 < d) (hK : K^d = ⊥) : J^d = ⊥ := ideal_pow_eq_bot_of_injOn A B f J K hmap hf d hd hK

include hmap hf in
theorem ideal_pow_succ_eq_bot_of_injOn_originalType (d : ℕ) (hK : K^d = ⊥) : J^(d+1) = ⊥ := ideal_pow_succ_eq_bot_of_injOn A B f J K hmap hf d hK

end IdealwiseInjectiveNilpotenceOriginalConsumer
end VasiuICM
