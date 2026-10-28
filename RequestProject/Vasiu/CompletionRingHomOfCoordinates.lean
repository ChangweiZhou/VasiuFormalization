import Mathlib.RingTheory.AdicCompletion.Algebra
noncomputable section
universe u
namespace VasiuICM

def completionRingHomOfCoordinates (B D : Type u) [CommRing B] [CommRing D]
    (J : Ideal B) {E : ℕ → Type u} [∀ n, CommRing (E n)]
    (ev : ∀ n, D →+* E n)
    (hev : ∀ x y : D, (∀ n, ev n x = ev n y) → x = y)
    (f : ∀ n, B →+* E n) (F : AdicCompletion J B → D)
    (hF : ∀ x n b, x.val (n+1) = Submodule.Quotient.mk b → ev n (F x) = f n b) :
    AdicCompletion J B →+* D where
  toFun := F
  map_one' := by
    apply hev
    intro n
    exact (hF 1 n 1 rfl).trans ((f n).map_one.trans (ev n).map_one.symm)
  map_zero' := by
    apply hev
    intro n
    exact (hF 0 n 0 rfl).trans ((f n).map_zero.trans (ev n).map_zero.symm)
  map_add' x y := by
    apply hev
    intro n
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
    have hbc : (x+y).val (n+1) = Submodule.Quotient.mk (b+c) := by
      rw [AdicCompletion.val_add_apply,← hb,← hc]
      rfl
    rw [map_add,hF (x+y) n (b+c) hbc,hF x n b hb.symm,hF y n c hc.symm,map_add]
  map_mul' x y := by
    apply hev
    intro n
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
    have hbc : (x*y).val (n+1) = Submodule.Quotient.mk (b*c) := by
      rw [AdicCompletion.val_mul,← hb,← hc]
      rfl
    rw [map_mul,hF (x*y) n (b*c) hbc,hF x n b hb.symm,hF y n c hc.symm,map_mul]

end VasiuICM
#print axioms VasiuICM.completionRingHomOfCoordinates
