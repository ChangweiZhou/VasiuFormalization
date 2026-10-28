import RequestProject.Vasiu.ProjectiveAdicMatrixUniformWeight

/-! A genuine coefficient-adic lift for the same homogeneous matrix: an
actual image element sufficiently deep in the target filtration has an
actual homogeneous preimage in the prescribed source filtration, uniformly
in charts and weights. This does not assert formal functions. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentShiftedMatrixDegree_uniform_adic_lift
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q) :
    ∃ c : ℕ, ∀ (J : Finset (Fin N)) (q : ℤ) (n : ℕ)
      (y : partialLaurentShiftedWeight N J R e q),
      y ∈ I ^ (n+c) • (⊤ : Submodule R (partialLaurentShiftedWeight N J R e q)) →
      y ∈ LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) →
      ∃ x : partialLaurentShiftedWeight N J R d q,
        x ∈ I ^ n • (⊤ : Submodule R (partialLaurentShiftedWeight N J R d q)) ∧ partialLaurentShiftedMatrixDegreeMap N J R d e f hf q x = y := by
  obtain ⟨c,hc⟩ := partialLaurentShiftedMatrixDegree_uniform_adic_control N R I d e f hf
  refine ⟨c,?_⟩
  intro J q n y hy hr
  let F := partialLaurentShiftedMatrixDegreeMap N J R d e f hf q
  have hlow : y ∈ I ^ n • LinearMap.range F := hc J q n ⟨hy,hr⟩
  refine Submodule.smul_induction_on hlow ?_ ?_
  · intro r hr z hz
    obtain ⟨x,rfl⟩ := hz
    exact ⟨r • x,Submodule.smul_mem_smul hr Submodule.mem_top,F.map_smul r x⟩
  · intro a b ha hb
    obtain ⟨x,hx,hfx⟩ := ha
    obtain ⟨z,hz,hfz⟩ := hb
    refine ⟨x+z,Submodule.add_mem _ hx hz,?_⟩
    rw [map_add,hfx,hfz]

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_uniform_adic_lift
