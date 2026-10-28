import RequestProject.Vasiu.FinitePolynomialCoefficientDescent

/-! One genuine finitely generated coefficient ring for a finite family
of polynomial presentations with varying variable and relation sets. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
variable (σ : ι → Type w) (κ : ι → Type z) [∀ i, Fintype (κ i)]

theorem exists_fg_int_subalgebra_polynomial_family_lifts
    (p : ∀ i, κ i → MvPolynomial (σ i) R) :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧
      ∃ p0 : ∀ i, κ i → MvPolynomial (σ i) R0,
        ∀ i j, MvPolynomial.map R0.val.toRingHom (p0 i j) = p i j := by
  classical
  let s : Finset R := Finset.univ.biUnion (fun i =>
    Finset.univ.biUnion (fun j => (p i j).coeffs))
  let R0 : Subalgebra ℤ R := Algebra.adjoin ℤ (s : Set R)
  have hf : R0.FG := Subalgebra.fg_adjoin_finset s
  have h (i : ι) (j : κ i) : p i j ∈ Set.range (MvPolynomial.map R0.val.toRingHom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro r hr
    have hrs : r ∈ s := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hr⟩⟩
    have hr0 : r ∈ R0 := Algebra.subset_adjoin hrs
    exact ⟨⟨r,hr0⟩,rfl⟩
  choose p0 hp0 using h
  exact ⟨R0,hf,p0,hp0⟩

end VasiuICM
#print axioms VasiuICM.exists_fg_int_subalgebra_polynomial_family_lifts
