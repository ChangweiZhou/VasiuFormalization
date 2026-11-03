import RequestProject.Reuse.WittRestrictedIdeal
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]

theorem wittRestrictedIdeal_map (f : A →+* B) (J : Ideal A) (K : Ideal B)
    (hJK : Ideal.map f J ≤ K) (w : WittVector p A)
    (hw : w ∈ wittRestrictedIdeal p A J) :
    WittVector.map f w ∈ wittRestrictedIdeal p B K := by
  constructor
  · intro n
    rw [WittVector.map_coeff]
    exact hJK (Ideal.mem_map_of_mem f (hw.1 n))
  · intro N
    obtain ⟨M,hM⟩ := hw.2 N
    refine ⟨M,?_⟩
    intro n hn
    rw [WittVector.map_coeff]
    have h : f (w.coeff n) ∈ Ideal.map f (J^N) := Ideal.mem_map_of_mem f (hM n hn)
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hJK N h
end VasiuICM
