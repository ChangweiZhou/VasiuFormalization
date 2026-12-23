import RequestProject.Vasiu.PartialLaurentHomogeneousAwayMap

/-! The native degree-zero homogeneous localization is exactly the weight-zero
part of the actual partial Laurent ring, including arbitrary nonreduced bases. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem partialLaurentHomogeneousAwayMap_monomial_preimage
    (e : partialLaurentExponent N J) (he : partialLaurentWeight N J e = 0) (r : R) :
    ∃ u : PartialLaurentHomogeneousAway N J R,
      partialLaurentHomogeneousAwayMap N J R u = AddMonoidAlgebra.single e r := by
  obtain ⟨n,d,hd,hp⟩ := partialLaurentWeightZero_homogeneousNumerator N J R e he r
  have hp' : MvPolynomial.monomial d r ∈
      MvPolynomial.homogeneousSubmodule (Fin N) R (n • J.card) := by
    simpa only [smul_eq_mul] using! hp
  let u := HomogeneousLocalization.Away.mk _
    (partialLaurentDenominator_homogeneous N J R) n (MvPolynomial.monomial d r) hp'
  refine ⟨u,?_⟩
  apply ((partialLaurentPolynomialMap_denominator_isUnit N J R).pow n).mul_left_inj.mp
  rw [partialLaurentHomogeneousAwayMap_mk_spec]
  simp only [partialLaurentPolynomialMap_denominator,AddMonoidAlgebra.single_pow,one_pow,
    AddMonoidAlgebra.single_mul_single,mul_one,partialLaurentPolynomialMap_monomial,hd]

theorem partialLaurentHomogeneousAwayMap_surjective_weightZero
    (f : PartialLaurentRing N J R) (hf : f ∈ partialLaurentWeightComponent N J R 0) :
    ∃ u : PartialLaurentHomogeneousAway N J R, partialLaurentHomogeneousAwayMap N J R u = f := by
  classical
  -- Mathlib v4.34: Laurent rings are a structure; read support and coefficients through `.coeff`.
  have hs : ∀ e : f.coeff.support, ∃ u : PartialLaurentHomogeneousAway N J R,
      partialLaurentHomogeneousAwayMap N J R u = AddMonoidAlgebra.single e.val (f.coeff e.val) := by
    intro e
    exact partialLaurentHomogeneousAwayMap_monomial_preimage N J R e.val (hf _ e.property) (f.coeff e.val)
  choose u hu using hs
  refine ⟨∑ e : f.coeff.support,u e,?_⟩
  rw [map_sum]
  simp_rw [hu]
  exact (Finset.sum_coe_sort (s := f.coeff.support)
    (f := fun e : partialLaurentExponent N J =>
      (AddMonoidAlgebra.single e (f.coeff e) : PartialLaurentRing N J R))).trans
      (AddMonoidAlgebra.sum_coeff_single f)

def partialLaurentHomogeneousAwayToWeightZero :
    PartialLaurentHomogeneousAway N J R →+* partialLaurentWeightComponent N J R 0 where
  toFun f := ⟨partialLaurentHomogeneousAwayMap N J R f,
    partialLaurentHomogeneousAwayMap_weightZero N J R f⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

def partialLaurentHomogeneousAwayEquiv :
    PartialLaurentHomogeneousAway N J R ≃+* partialLaurentWeightComponent N J R 0 :=
  RingEquiv.ofBijective (partialLaurentHomogeneousAwayToWeightZero N J R) ⟨
    fun a b h => partialLaurentHomogeneousAwayMap_injective N J R (congrArg (fun z : partialLaurentWeightComponent N J R 0 => z.val) h),
    fun f => by
      obtain ⟨u,hu⟩ := partialLaurentHomogeneousAwayMap_surjective_weightZero N J R f.val f.property
      exact ⟨u,Subtype.ext hu⟩⟩

end VasiuICM
#print axioms VasiuICM.partialLaurentHomogeneousAwayMap_surjective_weightZero
#print axioms VasiuICM.partialLaurentHomogeneousAwayEquiv
