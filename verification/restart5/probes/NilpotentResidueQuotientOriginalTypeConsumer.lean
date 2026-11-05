import RequestProject.Reuse.NilpotentResidueQuotient
noncomputable section
namespace VasiuICM
universe uA uK
variable (A : Type uA) [CommRing A] (k : Type uK) [CommRing k]
  (ρ : A →+* k) (I : Ideal A) (hI : I ≤ RingHom.ker ρ)

def consume_residueQuotientMap : (A ⧸ I) →+* k := by
  exact residueQuotientMap A k ρ I hI

theorem consume_residueQuotientMap_mk (a : A) :
    residueQuotientMap A k ρ I hI (Ideal.Quotient.mk I a) = ρ a := by
  exact residueQuotientMap_mk A k ρ I hI a

theorem consume_residueQuotientMap_surjective (hρ : Function.Surjective ρ) :
    Function.Surjective (residueQuotientMap A k ρ I hI) := by
  exact residueQuotientMap_surjective A k ρ I hI hρ

theorem consume_residueQuotientMap_kernel :
    RingHom.ker (residueQuotientMap A k ρ I hI) = Ideal.map (Ideal.Quotient.mk I) (RingHom.ker ρ) := by
  exact residueQuotientMap_kernel A k ρ I hI

theorem consume_residueQuotientMap_kernel_pow (N : ℕ) (hN : (RingHom.ker ρ)^N = ⊥) :
    (RingHom.ker (residueQuotientMap A k ρ I hI))^N = ⊥ := by
  exact residueQuotientMap_kernel_pow A k ρ I hI N hN

end VasiuICM
