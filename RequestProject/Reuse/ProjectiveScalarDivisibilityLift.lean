import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Operations
noncomputable section
namespace VasiuICM
universe uR uP uM
variable (R : Type uR) [CommRing R]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (M : Type uM) [AddCommGroup M] [Module R M]
theorem projectiveScalarDivisibilityLift_exists (r : R) (g : P →ₗ[R] M)
    (hg : LinearMap.range g ≤ (Ideal.span {r} : Ideal R) • (⊤ : Submodule R M)) :
    ∃ h : P →ₗ[R] M, (r • (LinearMap.id : M →ₗ[R] M)).comp h = g := by
  let f : M →ₗ[R] M := r • LinearMap.id
  have hmem : ∀ x : P, g x ∈ LinearMap.range f := by
    intro x
    have hx := hg (LinearMap.mem_range_self g x)
    rw [Submodule.ideal_span_singleton_smul] at hx
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists (g x) r (⊤ : Submodule R M)).mp hx
    exact ⟨y, hy⟩
  let g' : P →ₗ[R] LinearMap.range f := g.codRestrict (LinearMap.range f) hmem
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict g' f.surjective_rangeRestrict
  refine ⟨h, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (DFunLike.congr_fun hh x)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.projectiveScalarDivisibilityLift_exists
#print axioms VasiuICM.projectiveScalarDivisibilityLift_exists
