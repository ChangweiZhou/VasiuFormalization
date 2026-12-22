import RequestProject.Vasiu.ProjectiveAdicFinitePiFiltration
import RequestProject.Vasiu.PolynomialHomogeneousMatrixFinSyzygy
import RequestProject.Vasiu.OrderedLaurentShiftedKernelSurjection

/-! Uniform strictness of the ACTUAL ordered kernel inclusion, obtained
from a produced finite homogeneous polynomial syzygy and its controlled
localized lifts. Laurent modules are not assumed finite over R. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem orderedLaurentKernelCochainInclusion_uniform_strict
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ w x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d w →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e w) :
    ∃ k : ℕ, ∀ (w : ℤ) (q n : ℕ)
      (x : (orderedLaurentShiftedKernelCochainComplex R N d e f hf w).X q),
      (orderedLaurentShiftedKernelCochainInclusion R N d e f hf w).f q x ∈
        I ^ (k+n) • (⊤ : Submodule R ((orderedLaurentShiftedCochainComplex R N d w).X q)) →
      x ∈ I ^ n • (⊤ : Submodule R
        ((orderedLaurentShiftedKernelCochainComplex R N d e f hf w).X q)) := by
  obtain ⟨m,a,g,hg,hgrange,hgf⟩ :=
    polynomialHomogeneousMatrix_exists_fin_syzygy (ι := ι) R N d e f hf
  obtain ⟨k,hk⟩ := orderedLaurentShiftedMatrixTerm_uniform_adic_lift R N I a d g hg
  refine ⟨k,?_⟩
  intro w q n x hx
  have hr : x.val ∈ LinearMap.range (orderedLaurentShiftedMatrixTerm R N a d g hg w (q+1)) :=
    (orderedLaurentShiftedMatrixTerm_exact R N a d e g f hg hf hgf w (q+1) x.val).mp x.property
  obtain ⟨y,hy,heq⟩ := hk w (q+1) n x.val (by simpa only [Nat.add_comm] using! hx) hr
  let P := orderedLaurentShiftedKernelSurjectionTerm R N a d e g f hg hf hgf w (q+1)
  have hPy : P y = x := by
    apply Subtype.ext
    exact heq
  rw [← hPy]
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr z hz
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

end VasiuICM
#print axioms VasiuICM.orderedLaurentKernelCochainInclusion_uniform_strict
