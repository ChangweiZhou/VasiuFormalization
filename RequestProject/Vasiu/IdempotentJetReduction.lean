import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Idempotents

/-! Reduction of the SAME high-precision idempotent and its selected residue. -/
noncomputable section
universe u
namespace VasiuICM

theorem quotient_factor_preserves_selected_residue
    {B : Type u} [CommRing B] (I J q : Ideal B) (hIJ : I ≤ J) (hJq : J ≤ q)
    (e : B ⧸ I) (he : Ideal.Quotient.mk (q.map (Ideal.Quotient.mk I)) e = 1) :
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk J)) (Ideal.Quotient.factor hIJ e) = 1 := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective e
  have hb : b - 1 ∈ q := by
    have h := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he
    rw [← map_one (Ideal.Quotient.mk I), ← map_sub] at h
    change b - 1 ∈ (q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) at h
    simpa only [Ideal.comap_map_mk (hIJ.trans hJq)] using! h
  rw [Ideal.Quotient.factor_mk]
  apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
  rw [← map_one (Ideal.Quotient.mk J), ← map_sub]
  change b - 1 ∈ (q.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)
  rw [Ideal.comap_map_mk hJq]
  exact hb

def parameterPowerReduction {B : Type u} [CommRing B] (b : B) (n : ℕ) :
    (B ⧸ Ideal.span {b^(n+1)}) →+* (B ⧸ Ideal.span {b^n}) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    ⟨b, pow_succ b n⟩)

@[simp] theorem parameterPowerReduction_mk {B : Type u} [CommRing B]
    (b : B) (n : ℕ) (x : B) :
    parameterPowerReduction b n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

theorem parameterPowerReduction_idempotent {B : Type u} [CommRing B]
    (b : B) (n : ℕ) (e : B ⧸ Ideal.span {b^(n+1)}) (he : IsIdempotentElem e) :
    IsIdempotentElem (parameterPowerReduction b n e) := by
  change parameterPowerReduction b n e * parameterPowerReduction b n e = _
  rw [← map_mul, he]

theorem parameterPowerReduction_selected_residue {B : Type u} [CommRing B]
    (b : B) (n : ℕ) (q : Ideal B) (hn : 0 < n) (hb : b ∈ q)
    (e : B ⧸ Ideal.span {b^(n+1)})
    (he : Ideal.Quotient.mk (q.map (Ideal.Quotient.mk (Ideal.span {b^(n+1)}))) e = 1) :
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk (Ideal.span {b^n})))
      (parameterPowerReduction b n e) = 1 := by
  apply quotient_factor_preserves_selected_residue _ _ q _ _ e he
  exact Ideal.span_le.mpr (by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    exact Ideal.pow_mem_of_mem q hb n hn)

end VasiuICM
#print axioms VasiuICM.parameterPowerReduction_selected_residue
