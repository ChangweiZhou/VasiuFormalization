import Mathlib.RingTheory.AdicCompletion.RingHom

noncomputable section
namespace VasiuICM
variable {A B : Type*} [CommRing A] [CommRing B]
variable (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I ≤ J.comap f)

include hf in
theorem idealPower_le_comap_of_le (n : ℕ) : I ^ n ≤ (J ^ n).comap f :=
  (pow_le_pow_left' hf n).trans (Ideal.le_comap_pow f n)

def adicCompletionQuotientMap (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f (idealPower_le_comap_of_le I J f hf n)).comp
    (AdicCompletion.evalₐ I n).toRingHom

@[simp] theorem adicCompletionQuotientMap_of (n : ℕ) (a : A) :
    adicCompletionQuotientMap I J f hf n (AdicCompletion.of I A a) =
      Ideal.Quotient.mk (J ^ n) (f a) := by
  simp [adicCompletionQuotientMap]

theorem adicCompletion_factorPow_eval {m n : ℕ} (hle : m ≤ n)
    (z : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n z) =
      AdicCompletion.evalₐ I m z := by
  let hn : (I ^ n • ⊤ : Ideal A) ≤ I ^ n := le_of_eq (Ideal.mul_top _)
  let hm : (I ^ m • ⊤ : Ideal A) ≤ I ^ m := le_of_eq (Ideal.mul_top _)
  have hs (u : A ⧸ (I ^ n • ⊤ : Ideal A)) :
      Ideal.Quotient.factorPow I hle (Submodule.factor hn u) =
        Submodule.factor hm (AdicCompletion.transitionMap I A hle u) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    rfl
  calc
    _ = Ideal.Quotient.factorPow I hle
        (Submodule.factor hn (AdicCompletion.eval I A n z)) :=
      congrArg _ (AdicCompletion.factor_eval_eq_evalₐ I z hn).symm
    _ = Submodule.factor hm
        (AdicCompletion.transitionMap I A hle (AdicCompletion.eval I A n z)) := hs _
    _ = Submodule.factor hm (AdicCompletion.eval I A m z) :=
      congrArg _ (AdicCompletion.transitionMap_comp_eval_apply I A hle z)
    _ = _ := AdicCompletion.factor_eval_eq_evalₐ I z hm

end VasiuICM
#print axioms VasiuICM.idealPower_le_comap_of_le
#print axioms VasiuICM.adicCompletionQuotientMap
#print axioms VasiuICM.adicCompletionQuotientMap_of

#print axioms VasiuICM.adicCompletion_factorPow_eval
