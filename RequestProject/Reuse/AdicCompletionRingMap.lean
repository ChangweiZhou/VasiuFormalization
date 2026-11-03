import RequestProject.Reuse.AdicCompletionQuotientMaps

noncomputable section
namespace VasiuICM
variable {A B : Type*} [CommRing A] [CommRing B]
variable (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I ≤ J.comap f)

theorem adicCompletionQuotientMap_compatible {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (adicCompletionQuotientMap I J f hf n) =
      adicCompletionQuotientMap I J f hf m := by
  have hs (u : A ⧸ I ^ n) :
      Ideal.Quotient.factorPow J hle
          (Ideal.quotientMap (J ^ n) f (idealPower_le_comap_of_le I J f hf n) u) =
        Ideal.quotientMap (J ^ m) f (idealPower_le_comap_of_le I J f hf m)
          (Ideal.Quotient.factorPow I hle u) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    rfl
  ext z
  change _ = Ideal.quotientMap (J ^ m) f (idealPower_le_comap_of_le I J f hf m) (AdicCompletion.evalₐ I m z)
  rw [← adicCompletion_factorPow_eval I hle z]
  exact hs _

variable [IsAdicComplete J B]

def adicCompletionRingMap : AdicCompletion I A →+* B :=
  IsAdicComplete.liftRingHom J (adicCompletionQuotientMap I J f hf)
    (fun hle => adicCompletionQuotientMap_compatible I J f hf hle)

@[simp]
theorem adicCompletionRingMap_eval (n : ℕ) (z : AdicCompletion I A) :
    Ideal.Quotient.mk (J ^ n) (adicCompletionRingMap I J f hf z) =
      adicCompletionQuotientMap I J f hf n z :=
  IsAdicComplete.mk_liftRingHom _ _ _ _ _

@[simp]
theorem adicCompletionRingMap_of (a : A) :
    adicCompletionRingMap I J f hf (AdicCompletion.of I A a) = f a := by
  have heq : (fun _ : Unit => adicCompletionRingMap I J f hf (AdicCompletion.of I A a)) =
      (fun _ : Unit => f a) := IsHausdorff.funext' J (by intro n u; simp)
  exact congrFun heq ()

end VasiuICM
#print axioms VasiuICM.adicCompletionQuotientMap_compatible
#print axioms VasiuICM.adicCompletionRingMap
#print axioms VasiuICM.adicCompletionRingMap_eval
#print axioms VasiuICM.adicCompletionRingMap_of
