import RequestProject.Vasiu.SelectedRankOneAlgebraTrace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! A genuine selected factor algebra equivalence produces the rank-one
multiplication formula; it is not an extra input. The complement may be
nonreduced. No basis of the complementary summand is chosen. -/
noncomputable section
namespace VasiuICM
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B]

theorem algebraTrace_of_selectedFactorEquiv
    (e : B) (he : IsIdempotentElem e)
    (E : (B ⧸ Ideal.span {1-e}) ≃ₐ[R] R) (b : B) :
    Algebra.trace R B (e*b) = E (Ideal.Quotient.mk _ b) := by
  let J : Ideal B := Ideal.span {1-e}
  let σ : B →ₐ[R] R := E.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  have hq (c : B) : Ideal.Quotient.mk J c =
      Ideal.Quotient.mk J (algebraMap R B (σ c)) := by
    apply E.injective
    change σ c = E (algebraMap R (B ⧸ J) (σ c))
    rw [E.commutes]
    rfl
  have hm (c : B) : e*c = σ c • e := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hq c))
    have hz : e * (c - algebraMap R B (σ c)) = 0 := by
      rw [hd]
      calc
        e * ((1-e)*d) = (e-e*e)*d := by ring
        _ = 0 := by rw [he, sub_self, zero_mul]
    apply sub_eq_zero.mp
    simpa only [mul_sub, Algebra.smul_def, mul_comm] using! hz
  have hqe : Ideal.Quotient.mk J e = 1 := by
    apply Ideal.Quotient.eq.mpr
    have h : 1-e ∈ J := Ideal.subset_span (Set.mem_singleton _)
    simpa only [neg_sub] using! J.neg_mem h
  have hσ : σ e = 1 := by
    change E (Ideal.Quotient.mk J e) = 1
    rw [hqe, map_one]
  exact algebraTrace_selected_rankOne R B σ e hσ hm b
end VasiuICM
#print axioms VasiuICM.algebraTrace_of_selectedFactorEquiv
