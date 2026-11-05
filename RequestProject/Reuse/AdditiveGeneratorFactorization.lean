import RequestProject.Reuse.AdditiveDifferentialCokernelEquiv
noncomputable section
namespace VasiuICM
universe uT uA uB uC
variable (T : Type uT) (A : Type uA) (B : Type uB) (C : Type uC)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (mk : T → A) (e : A ≃+ B) (j : B →+ C) (f : A →+ C)
  (hmk : Function.Surjective mk) (hgen : ∀ t, j (e (mk t)) = f (mk t))
include hmk hgen in
/-- Surjective generators detect the actual factorization, without an assumed map equality. -/
theorem additiveGeneratorFactorization (a : A) : j (e a) = f a := by
  obtain ⟨t, rfl⟩ := hmk a
  exact hgen t
include hmk hgen in
theorem additiveGeneratorFactorization_injective (hj : Function.Injective j) :
    Function.Injective f := by
  intro a b hab
  apply e.injective
  apply hj
  exact (additiveGeneratorFactorization T A B C mk e j f hmk hgen a).trans
    (hab.trans (additiveGeneratorFactorization T A B C mk e j f hmk hgen b).symm)
include hmk hgen in
theorem additiveGeneratorFactorization_range : f.range = j.range := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, additiveGeneratorFactorization T A B C mk e j f hmk hgen a⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, (additiveGeneratorFactorization T A B C mk e j f hmk hgen a).symm⟩
end VasiuICM
