import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
universe u v w z
open Module
namespace VasiuICM

/-- Extend a basis by a prescribed section of leading coefficient one.
The new entry is literally the chosen section, not an unspecified quotient lift. -/
theorem exists_basis_extension_of_leading_one
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    {ι : Type z} (i : M →ₗ[R] N) (hi : Function.Injective i)
    (ℓ : N →ₗ[R] R) (hk : LinearMap.ker ℓ = LinearMap.range i)
    (s : N) (hs : ℓ s = 1) (b : Basis ι R M) :
    ∃ B : Basis (ι ⊕ Fin 1) R N,
      (∀ j, B (Sum.inl j) = i (b j)) ∧ B (Sum.inr 0) = s := by
  have hzero (x : M) : ℓ (i x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hk]
    exact ⟨x,rfl⟩
  let E : M × R →ₗ[R] N := i.coprod ((LinearMap.id : R →ₗ[R] R).smulRight s)
  have hE : Function.Bijective E := by
    constructor
    · intro a c h
      change i a.1 + a.2 • s = i c.1 + c.2 • s at h
      have hr : a.2 = c.2 := by
        have hh := congrArg ℓ h
        simpa [hzero,hs] using! hh
      apply Prod.ext
      · apply hi
        have hh : i a.1 + c.2 • s = i c.1 + c.2 • s := by
          simpa only [hr] using! h
        exact add_right_cancel hh
      · exact hr
    · intro z
      have hz : z - ℓ z • s ∈ LinearMap.range i := by
        rw [← hk,LinearMap.mem_ker]
        simp [hs]
      obtain ⟨x,hx⟩ := hz
      refine ⟨(x,ℓ z),?_⟩
      change i x + ℓ z • s = z
      rw [hx]
      exact sub_add_cancel _ _
  let e := LinearEquiv.ofBijective E hE
  let B := (b.prod (Basis.singleton (Fin 1) R)).map e
  refine ⟨B,?_,?_⟩
  · intro j
    change E ((b.prod (Basis.singleton (Fin 1) R)) (Sum.inl j)) = i (b j)
    rw [Basis.prod_apply]
    simp [E]
  · change E ((b.prod (Basis.singleton (Fin 1) R)) (Sum.inr 0)) = s
    rw [Basis.prod_apply]
    simp [E,Basis.singleton_apply]

end VasiuICM
#print axioms VasiuICM.exists_basis_extension_of_leading_one
