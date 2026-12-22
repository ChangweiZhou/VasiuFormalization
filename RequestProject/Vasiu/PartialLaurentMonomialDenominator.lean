import RequestProject.Vasiu.PartialLaurentExponentAlgebra

/-! Literal denominator monomial and common-denominator representatives of
partial Laurent monomials, retaining the actual structural polynomial map. -/
noncomputable section
universe u
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N))

def partialLaurentDenominatorNat : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ J then 1 else 0)

@[simp] theorem partialLaurentNatExponent_denominator :
    partialLaurentNatExponent N J (partialLaurentDenominatorNat N J) =
      partialLaurentDenominatorExponent N J := by
  apply Subtype.ext
  funext i
  simp [partialLaurentNatExponent,partialLaurentDenominatorNat,partialLaurentDenominatorExponent]

theorem partialLaurentExponent_represent (e : partialLaurentExponent N J) :
    ∃ (n : ℕ) (d : Fin N →₀ ℕ),
      e + n • partialLaurentDenominatorExponent N J = partialLaurentNatExponent N J d := by
  obtain ⟨n,hn⟩ := partialLaurentExponent_clear N J e
  refine ⟨n,Finsupp.equivFunOnFinite.symm
    (fun i => (e.val i + n * (partialLaurentDenominatorExponent N J).val i).toNat),?_⟩
  apply Subtype.ext
  funext i
  simpa [partialLaurentNatExponent,nsmul_eq_mul] using! (Int.toNat_of_nonneg (hn i)).symm

variable (R : Type u) [CommRing R]
def partialLaurentDenominator : MvPolynomial (Fin N) R :=
  MvPolynomial.monomial (partialLaurentDenominatorNat N J) 1

@[simp] theorem partialLaurentPolynomialMap_monomial (d : Fin N →₀ ℕ) (r : R) :
    partialLaurentPolynomialMap N J R (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single (partialLaurentNatExponent N J d) r := by
  exact AddMonoidAlgebra.mapDomain_single

@[simp] theorem partialLaurentPolynomialMap_denominator :
    partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R) =
      AddMonoidAlgebra.single (partialLaurentDenominatorExponent N J) (1 : R) := by
  simp [partialLaurentDenominator]

theorem partialLaurentPolynomialMap_denominator_isUnit :
    IsUnit (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R)) := by
  classical
  let negδ : partialLaurentExponent N J :=
    ⟨fun i => if i ∈ J then -1 else 0,by intro i hi; simp [hi]⟩
  have hδ : partialLaurentDenominatorExponent N J + negδ = 0 := by
    apply Subtype.ext; funext i
    by_cases hi : i ∈ J <;> simp [partialLaurentDenominatorExponent,negδ,hi]
  rw [partialLaurentPolynomialMap_denominator]
  refine ⟨⟨AddMonoidAlgebra.single (partialLaurentDenominatorExponent N J) 1,
    AddMonoidAlgebra.single negδ 1,?_,?_⟩,rfl⟩
  · simp [AddMonoidAlgebra.single_mul_single,hδ,AddMonoidAlgebra.one_def]
  · rw [mul_comm]
    simp [AddMonoidAlgebra.single_mul_single,hδ,AddMonoidAlgebra.one_def]

theorem partialLaurentMonomial_clear (e : partialLaurentExponent N J) (r : R) :
    ∃ (n : ℕ) (d : Fin N →₀ ℕ),
      (AddMonoidAlgebra.single e r : PartialLaurentRing N J R) *
        (partialLaurentPolynomialMap N J R (partialLaurentDenominator N J R)) ^ n =
      partialLaurentPolynomialMap N J R (MvPolynomial.monomial d r) := by
  obtain ⟨n,d,hd⟩ := partialLaurentExponent_represent N J e
  refine ⟨n,d,?_⟩
  simp only [partialLaurentPolynomialMap_denominator,AddMonoidAlgebra.single_pow,
    one_pow,AddMonoidAlgebra.single_mul_single,mul_one,
    partialLaurentPolynomialMap_monomial,hd]

end VasiuICM
#print axioms VasiuICM.partialLaurentPolynomialMap_denominator_isUnit
#print axioms VasiuICM.partialLaurentMonomial_clear
