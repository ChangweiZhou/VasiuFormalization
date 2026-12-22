import RequestProject.Vasiu.PolynomialHomogeneousMatrixSyzygy
import Mathlib.LinearAlgebra.Pi

/-! Small finite labels for the same syzygy matrix. Reindexing is an actual
linear equivalence of coefficient vectors, not a new choice of relations. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (A : Type u) [CommRing A] (ι : Type v) [Fintype ι]

def finiteFreeFinCoordinates : (Fin (Fintype.card ι) → A) ≃ₗ[A] (ι → A) :=
  LinearEquiv.piCongrLeft' A (fun _ : Fin (Fintype.card ι) => A) (Fintype.equivFin ι).symm

@[simp] theorem finiteFreeFinCoordinates_apply
    (x : Fin (Fintype.card ι) → A) (j : ι) :
    finiteFreeFinCoordinates A ι x j = x (Fintype.equivFin ι j) := rfl

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {κ : Type w} [Fintype κ]

theorem polynomialHomogeneousMatrix_exists_fin_syzygy
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n) :
    ∃ (m : ℕ) (a : Fin m → ℤ)
      (g : (Fin m → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
        (ι → MvPolynomial (Fin N) R)),
      (∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n →
        g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n) ∧
      LinearMap.range g = f.ker ∧ Function.Exact g f := by
  classical
  obtain ⟨s,a,ha,hr,hex,hhom,hker,hfg⟩ :=
    polynomialHomogeneousMatrix_exists_syzygy R N d e f hf
  let E := finiteFreeFinCoordinates (MvPolynomial (Fin N) R) s
  let b : Fin (Fintype.card s) → ℤ := fun j => a ((Fintype.equivFin s).symm j)
  let g := (homogeneousFinsetMap (A := MvPolynomial (Fin N) R) s).comp E.toLinearMap
  have hgrange : LinearMap.range g = f.ker := by
    rw [← hr]
    apply le_antisymm
    · rintro y ⟨x,rfl⟩
      exact ⟨E x,rfl⟩
    · rintro y ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := E.surjective x
      exact ⟨z,rfl⟩
  refine ⟨Fintype.card s,b,g,?_,hgrange,LinearMap.exact_iff.mpr hgrange.symm⟩
  intro n x hx
  apply hhom n (E x)
  intro j
  change x (Fintype.equivFin s j) ∈ polynomialIntegralPiece (Fin N) R (n-a j)
  have h := hx (Fintype.equivFin s j)
  simpa only [b,Equiv.symm_apply_apply,finiteFreeFinCoordinates_apply] using! h

end VasiuICM
#print axioms VasiuICM.polynomialHomogeneousMatrix_exists_fin_syzygy
