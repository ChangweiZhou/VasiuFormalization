import RequestProject.Vasiu.UniformTrisectionRecoveredGenerators
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.FiniteType

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-! # The actual canonical marked-fibre algebra map is an isomorphism

The two reconstructed elements map to the existing Kummer generators, proving
surjectivity of fibreToTrisection. The explicit rank-nine power bases supply
a linear embedding, and Orzech's theorem proves injectivity of that same map.
No algebra isomorphism is chosen from a rank count alone.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open WeierstrassCubic WeierstrassCubic.Tripling Polynomial
variable (L : TowerLevel)

local instance : Module.Free L.S L.T := tri_free L.uP
local instance : Module.Finite L.S L.T := tri_finite L.uP

/-- The actual two recovered roots generate the entire existing trisection algebra. -/
theorem fibreToTrisection_surjective : Function.Surjective L.fibreToTrisection := by
  have hu : u2 L.uP ∈ L.fibreToTrisection.range :=
    ⟨L.recoveredU, L.fibreToTrisection_recoveredU⟩
  have hv : vv L.al L.w L.XP L.YP L.uP ∈ L.fibreToTrisection.range :=
    ⟨L.recoveredV, L.fibreToTrisection_recoveredV⟩
  have hc (b : Tri1 L.YP) : algebraMap (Tri1 L.YP) L.T b ∈ L.fibreToTrisection.range := by
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simpa only [map_add] using! L.fibreToTrisection.range.add_mem hp hq
      | monomial n b =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← IsScalarTower.algebraMap_apply]
        exact L.fibreToTrisection.range.mul_mem
          (L.fibreToTrisection.range.algebraMap_mem b) (L.fibreToTrisection.range.pow_mem hu n)
  change ∀ z : L.T, z ∈ L.fibreToTrisection.range
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add] using! L.fibreToTrisection.range.add_mem hp hq
    | monomial n b =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact L.fibreToTrisection.range.mul_mem (hc b) (L.fibreToTrisection.range.pow_mem hv n)

theorem fibreAlgebra_finrank [Nontrivial L.S] : Module.finrank L.S L.PFibreAlgebra = 9 := by
  have h := (AdjoinRoot.powerBasis' (fibreXPolynomial_monic L.a1 L.a3 L.markedPx)).finrank
  simpa only [AdjoinRoot.powerBasis'_dim, fibreXPolynomial_natDegree] using! h

theorem trisection_finrank [Nontrivial L.S] : Module.finrank L.S L.T = 9 := by
  have h1 : Module.finrank L.S (Tri1 L.YP) = 3 := by
    have h := (AdjoinRoot.powerBasis' (CubeRootExtension.monic L.YP)).finrank
    simpa only [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C] using! h
  letI : Nontrivial (Tri1 L.YP) := Module.nontrivial_of_finrank_pos (R := L.S) (by rw [h1]; decide)
  have h2 : Module.finrank (Tri1 L.YP) L.T = 3 := by
    have h := (AdjoinRoot.powerBasis' (CubeRootExtension.monic (radT L.al L.w L.XP L.YP L.uP))).finrank
    simpa only [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C] using! h
  have h := Module.finrank_mul_finrank L.S (Tri1 L.YP) L.T
  rw [h1, h2] at h
  exact h.symm

/-- Injectivity applies to the actual map whose root images were proved above. -/
theorem fibreToTrisection_injective : Function.Injective L.fibreToTrisection := by
  rcases subsingleton_or_nontrivial L.S with hS | hS
  · letI := hS
    have h0 : (0 : L.PFibreAlgebra) = 1 := by
      simpa only [map_zero, map_one] using!
        congrArg (algebraMap L.S L.PFibreAlgebra) (Subsingleton.elim (0 : L.S) 1)
    letI : Subsingleton L.PFibreAlgebra := subsingleton_of_zero_eq_one h0
    intro x y _
    exact Subsingleton.elim x y
  · letI := hS
    let e : L.PFibreAlgebra ≃ₗ[L.S] L.T := LinearEquiv.ofFinrankEq _ _
      (by rw [L.fibreAlgebra_finrank, L.trisection_finrank])
    exact OrzechProperty.injective_of_surjective_of_injective
      e.toLinearMap L.fibreToTrisection.toLinearMap e.injective L.fibreToTrisection_surjective

/-- The canonical algebra comparison, with its proved actual inverse. -/
def fibreToTrisectionEquiv : L.PFibreAlgebra ≃ₐ[L.S] L.T :=
  AlgEquiv.ofBijective L.fibreToTrisection
    ⟨L.fibreToTrisection_injective, L.fibreToTrisection_surjective⟩

@[simp] theorem fibreToTrisectionEquiv_apply (x : L.PFibreAlgebra) :
    L.fibreToTrisectionEquiv x = L.fibreToTrisection x := rfl

theorem fibreToTrisectionEquiv_inverse_u :
    L.fibreToTrisectionEquiv.symm (u2 L.uP) = L.recoveredU := by
  apply L.fibreToTrisectionEquiv.injective
  rw [AlgEquiv.apply_symm_apply, fibreToTrisectionEquiv_apply, fibreToTrisection_recoveredU]

theorem fibreToTrisectionEquiv_inverse_v :
    L.fibreToTrisectionEquiv.symm (vv L.al L.w L.XP L.YP L.uP) = L.recoveredV := by
  apply L.fibreToTrisectionEquiv.injective
  rw [AlgEquiv.apply_symm_apply, fibreToTrisectionEquiv_apply, fibreToTrisection_recoveredV]

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisection_surjective
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisectionEquiv
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisectionEquiv_inverse_u
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisectionEquiv_inverse_v
