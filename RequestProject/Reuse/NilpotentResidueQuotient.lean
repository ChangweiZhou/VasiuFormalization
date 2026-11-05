import Mathlib.RingTheory.Ideal.Quotient.Operations
noncomputable section
namespace VasiuICM
universe uA uK
variable (A : Type uA) [CommRing A] (k : Type uK) [CommRing k]
  (ρ : A →+* k) (I : Ideal A) (hI : I ≤ RingHom.ker ρ)

def residueQuotientMap : (A ⧸ I) →+* k := Ideal.Quotient.lift I ρ hI

theorem residueQuotientMap_mk (a : A) :
    residueQuotientMap A k ρ I hI (Ideal.Quotient.mk I a) = ρ a := rfl

theorem residueQuotientMap_surjective (hρ : Function.Surjective ρ) :
    Function.Surjective (residueQuotientMap A k ρ I hI) := by
  intro x
  obtain ⟨a,ha⟩ := hρ x
  exact ⟨Ideal.Quotient.mk I a,ha⟩

theorem residueQuotientMap_kernel :
    RingHom.ker (residueQuotientMap A k ρ I hI) = Ideal.map (Ideal.Quotient.mk I) (RingHom.ker ρ) := by
  have hc : Ideal.comap (Ideal.Quotient.mk I) (RingHom.ker (residueQuotientMap A k ρ I hI)) = RingHom.ker ρ := by
    rfl
  rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem residueQuotientMap_kernel_pow (N : ℕ) (hN : (RingHom.ker ρ)^N = ⊥) :
    (RingHom.ker (residueQuotientMap A k ρ I hI))^N = ⊥ := by
  rw [residueQuotientMap_kernel, ← Ideal.map_pow, hN, Ideal.map_bot]
end VasiuICM
