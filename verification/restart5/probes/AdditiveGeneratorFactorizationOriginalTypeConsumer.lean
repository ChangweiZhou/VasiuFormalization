import RequestProject.Reuse.AdditiveGeneratorFactorization
noncomputable section
open VasiuICM
namespace AdditiveGeneratorFactorizationOriginalConsumer
universe uT uA uB uC
variable (T : Type uT) (A : Type uA) (B : Type uB) (C : Type uC)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (mk : T → A) (e : A ≃+ B) (j : B →+ C) (f : A →+ C)
  (hmk : Function.Surjective mk) (hgen : ∀ t, j (e (mk t)) = f (mk t))
include hmk hgen in
theorem additiveGeneratorFactorization_originalType (a : A) : j (e a) = f a := by
  exact VasiuICM.additiveGeneratorFactorization T A B C mk e j f hmk hgen a

include hmk hgen in
theorem additiveGeneratorFactorization_injective_originalType (hj : Function.Injective j) :
    Function.Injective f := by
  exact VasiuICM.additiveGeneratorFactorization_injective T A B C mk e j f hmk hgen hj

include hmk hgen in
theorem additiveGeneratorFactorization_range_originalType : f.range = j.range := by
  exact VasiuICM.additiveGeneratorFactorization_range T A B C mk e j f hmk hgen

end AdditiveGeneratorFactorizationOriginalConsumer
