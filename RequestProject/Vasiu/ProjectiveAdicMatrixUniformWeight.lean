import RequestProject.Vasiu.ProjectiveAdicMatrixScalarFiltration
import RequestProject.Vasiu.ProjectiveAdicMatrixWeightFiltration

/-! Uniform coefficient-adic control on the SAME actual homogeneous matrix
on all partial-Laurent charts and all integral weights. This is a genuine
fixed-weight Artin--Rees inclusion, not formal functions or a claim that
Laurent terms are finite over the coefficient ring. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentShiftedMatrixDegree_uniform_adic_control
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q) :
    ∃ c : ℕ, ∀ (J : Finset (Fin N)) (q : ℤ) (n : ℕ),
      I ^ (n+c) • ⊤ ⊓
          LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) ≤
        I ^ n • LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf q) := by
  obtain ⟨c,hc⟩ := partialLaurentFiniteMatrix_uniform_artinRees_originalScalars N R I f
  refine ⟨c,?_⟩
  intro J q n y hy
  let F := (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
    (PartialLaurentRing N J R) f).restrictScalars R
  have hyhigh : (y : κ → PartialLaurentRing N J R) ∈
      I ^ (n+c) • (⊤ : Submodule R (κ → PartialLaurentRing N J R)) := by
    have hh : ∀ z : partialLaurentShiftedWeight N J R e q,
        z ∈ I ^ (n+c) • (⊤ : Submodule R (partialLaurentShiftedWeight N J R e q)) →
        (z : κ → PartialLaurentRing N J R) ∈
          I ^ (n+c) • (⊤ : Submodule R (κ → PartialLaurentRing N J R)) := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr z hz
        exact Submodule.smul_mem_smul hr (Submodule.mem_top)
      · intro a b ha hb
        exact Submodule.add_mem _ ha hb
    exact hh y hy.1
  have hyrange : (y : κ → PartialLaurentRing N J R) ∈ LinearMap.range F :=
    (partialLaurentShiftedMatrixDegree_mem_range_iff N J R d e f hf q y).mp hy.2
  have har := hc J (n+c) (Nat.le_add_left c n)
  dsimp only at har
  have hymid : (y : κ → PartialLaurentRing N J R) ∈
      I ^ n • (I ^ c • ⊤ ⊓ LinearMap.range F) := by
    have hh : (y : κ → PartialLaurentRing N J R) ∈
        I ^ (n+c) • ⊤ ⊓ LinearMap.range F := ⟨hyhigh,hyrange⟩
    rw [har,Nat.add_sub_cancel] at hh
    exact hh
  have hylow : (y : κ → PartialLaurentRing N J R) ∈ I ^ n • LinearMap.range F :=
    (Submodule.smul_mono le_rfl inf_le_right) hymid
  exact partialLaurentShiftedMatrixDegree_smul_range_of_full N J R d e f hf q (I ^ n) y hylow

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_uniform_adic_control
