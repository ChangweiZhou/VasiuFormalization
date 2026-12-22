import RequestProject.Vasiu.PadicResidueCompositeKernel

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicResidue_natCast_sub_dvd {q : ℕ} [Fact q.Prime]
    {A : Type*} [CommRing A] (e : A ≃+* PadicInt q) (k : ℕ) (x : A) (n : ℕ)
    (hx : PadicInt.toZModPow k (e x) = (n : ZMod (q^k))) :
    (q : A)^k ∣ x-(n : A) := by
  apply padicResidue_comp_zero_dvd e (RingHom.id A) k
  change PadicInt.toZModPow k (e (x-(n : A))) = 0
  rw [map_sub,map_natCast,map_sub,map_natCast,hx,sub_self]

end VasiuICM
#print axioms VasiuICM.padicResidue_natCast_sub_dvd
