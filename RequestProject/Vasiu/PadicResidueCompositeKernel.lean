import Mathlib.NumberTheory.Padics.RingHoms

/-! Kernel transfer through a ring equivalence and a ring map, proved before
specializing to dependent completion-integer carriers. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicResidue_comp_zero_dvd {q : ℕ} [Fact q.Prime]
    {A C : Type*} [CommRing A] [CommRing C]
    (e : A ≃+* PadicInt q) (f : C →+* A) (k : ℕ) (x : C)
    (hx : PadicInt.toZModPow k ((e.toRingHom.comp f) x) = 0) :
    (q : A)^k ∣ f x := by
  change PadicInt.toZModPow k (e (f x)) = 0 at hx
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨e.symm y,?_⟩
  have h := congrArg e.symm hy
  simpa only [map_mul,map_pow,map_natCast,RingEquiv.symm_apply_apply] using! h

end VasiuICM
#print axioms VasiuICM.padicResidue_comp_zero_dvd
