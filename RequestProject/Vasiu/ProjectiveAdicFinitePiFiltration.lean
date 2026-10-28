import RequestProject.Vasiu.ProjectiveAdicMatrixControlledLift
import RequestProject.Vasiu.OrderedLaurentImageCochain
import Mathlib.LinearAlgebra.Pi

/-! Finite ordered-chart products retain the actual coefficient-adic
filtration. The finiteness is of the chart index, not of Laurent modules. -/
noncomputable section
universe u v w
namespace VasiuICM

lemma linearMap_mem_ideal_smul_top
    {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (I : Ideal R) (f : M →ₗ[R] V)
    {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    f x ∈ I • (⊤ : Submodule R V) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr x hx
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

lemma finitePi_mem_ideal_smul_top_iff
    {R : Type u} [CommRing R] {α : Type v} [Fintype α]
    (M : α → Type w) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (I : Ideal R) (x : ∀ a, M a) :
    x ∈ I • (⊤ : Submodule R (∀ a, M a)) ↔
      ∀ a, x a ∈ I • (⊤ : Submodule R (M a)) := by
  classical
  constructor
  · intro hx a
    exact linearMap_mem_ideal_smul_top I (LinearMap.proj a) hx
  · intro hx
    rw [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro a ha
    exact linearMap_mem_ideal_smul_top I (LinearMap.single R M a) (hx a)

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem orderedLaurentShiftedMatrixTerm_uniform_adic_lift
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q) :
    ∃ c : ℕ, ∀ (q : ℤ) (m n : ℕ) (y : OrderedLaurentShiftedTerm R N e q m),
      y ∈ I ^ (n+c) • (⊤ : Submodule R (OrderedLaurentShiftedTerm R N e q m)) →
      y ∈ LinearMap.range (orderedLaurentShiftedMatrixTerm R N d e f hf q m) →
      ∃ x : OrderedLaurentShiftedTerm R N d q m,
        x ∈ I ^ n • (⊤ : Submodule R (OrderedLaurentShiftedTerm R N d q m)) ∧
          orderedLaurentShiftedMatrixTerm R N d e f hf q m x = y := by
  classical
  obtain ⟨c,hc⟩ := partialLaurentShiftedMatrixDegree_uniform_adic_lift N R I d e f hf
  refine ⟨c,?_⟩
  intro q m n y hy hr
  obtain ⟨z,hz⟩ := hr
  have hycoord := (finitePi_mem_ideal_smul_top_iff _ (I ^ (n+c)) y).mp hy
  have hcoord : ∀ S : OrderedLaurentIndex N m,
      ∃ x : partialLaurentShiftedWeight N (orderedLaurentCoordinateSet S) R d q,
        x ∈ I ^ n • (⊤ : Submodule R
          (partialLaurentShiftedWeight N (orderedLaurentCoordinateSet S) R d q)) ∧
        partialLaurentShiftedMatrixDegreeMap N (orderedLaurentCoordinateSet S) R d e f hf q x = y S := by
    intro S
    apply hc (orderedLaurentCoordinateSet S) q n (y S) (hycoord S)
    exact ⟨z S,congrFun hz S⟩
  choose x hx heq using hcoord
  refine ⟨x,(finitePi_mem_ideal_smul_top_iff _ (I ^ n) x).mpr hx,?_⟩
  funext S
  exact heq S

end VasiuICM
#print axioms VasiuICM.finitePi_mem_ideal_smul_top_iff
#print axioms VasiuICM.orderedLaurentShiftedMatrixTerm_uniform_adic_lift
