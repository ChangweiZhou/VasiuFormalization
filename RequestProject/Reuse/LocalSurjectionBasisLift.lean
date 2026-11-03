import RequestProject.Reuse.LocalBasisAutomorphismLift
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f)
    (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (ι κ : Type*) [Fintype ι] (b : Module.Basis ι A M) (c : Module.Basis ι B N)
    (r : M →ₛₗ[f] N) (hr : ∀ i, r (b i) = c i)
include hf hr

theorem localSurjection_exists_basis_lift (d : Module.Basis κ B N) :
    ∃ b' : Module.Basis κ A M, ∀ i, r (b' i) = d i := by
  let e : ι ≃ κ := c.indexEquiv d
  let V : N ≃ₗ[B] N := c.equiv d e
  obtain ⟨U,hU⟩ := localBasisAutomorphism_exists_lift A B f M N ι b c r hf hr V
  refine ⟨(b.map U).reindex e, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, hU, hr]
  change c.equiv d e (c (e.symm i)) = d i
  rw [Module.Basis.equiv_apply, e.apply_symm_apply]
end VasiuICM
