import RequestProject.Vasiu.PartialLaurentMonomialDenominator
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! The actual partial Laurent ring is the localization of the polynomial
ring at its literal indicator monomial, with no finiteness premise on R. -/
noncomputable section
universe u
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

instance partialLaurentPolynomialAlgebra :
    Algebra (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) :=
  (partialLaurentPolynomialMap N J R).toRingHom.toAlgebra

theorem partialLaurent_clear (f : PartialLaurentRing N J R) :
    ∃ (n : ℕ) (a : MvPolynomial (Fin N) R),
      f * (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R)) ^ n =
        partialLaurentPolynomialMap N J R a := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,by simp⟩
  | single e r =>
      obtain ⟨n,d,h⟩ := partialLaurentMonomial_clear N J R e r
      exact ⟨n,MvPolynomial.monomial d r,h⟩
  | add f g hf hg =>
      obtain ⟨n,a,ha⟩ := hf
      obtain ⟨m,b,hb⟩ := hg
      let t := partialLaurentDenominator N J R
      let φ := partialLaurentPolynomialMap N J R
      refine ⟨n+m,a*t^m+b*t^n,?_⟩
      change @HMul.hMul (PartialLaurentRing N J R) (PartialLaurentRing N J R)
        (PartialLaurentRing N J R) inferInstance (f+g) ((φ t)^(n+m)) = φ (a*t^m+b*t^n)
      rw [map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,pow_add]
      ring

instance partialLaurent_isLocalization :
    IsLocalization.Away (partialLaurentDenominator N J R) (PartialLaurentRing N J R) where
  map_units y := by
    obtain ⟨n,hn⟩ := y.property
    change IsUnit (partialLaurentPolynomialMap N J R y.val)
    rw [← hn,map_pow]
    exact (partialLaurentPolynomialMap_denominator_isUnit N J R).pow n
  surj f := by
    obtain ⟨n,a,ha⟩ := partialLaurent_clear N J R f
    refine ⟨(a,⟨(partialLaurentDenominator N J R)^n,⟨n,rfl⟩⟩),?_⟩
    change f * partialLaurentPolynomialMap N J R ((partialLaurentDenominator N J R)^n) = _
    rw [map_pow]
    exact ha
  exists_of_eq := by
    intro a b h
    have hab : a=b := partialLaurentPolynomialMap_injective N J R h
    subst b
    exact ⟨1,rfl⟩

def partialLaurentLocalizationEquiv :
    Localization.Away (partialLaurentDenominator N J R) ≃ₐ[MvPolynomial (Fin N) R]
      PartialLaurentRing N J R :=
  IsLocalization.algEquiv (Submonoid.powers (partialLaurentDenominator N J R)) _ _

@[simp] theorem partialLaurentLocalizationEquiv_algebraMap (f : MvPolynomial (Fin N) R) :
    partialLaurentLocalizationEquiv N J R (algebraMap _ _ f) =
      partialLaurentPolynomialMap N J R f :=
  (partialLaurentLocalizationEquiv N J R).commutes f

end VasiuICM
#print axioms VasiuICM.partialLaurent_clear
#print axioms VasiuICM.partialLaurent_isLocalization
#print axioms VasiuICM.partialLaurentLocalizationEquiv
