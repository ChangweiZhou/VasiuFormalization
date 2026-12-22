import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Operations
noncomputable section
namespace VasiuICM
universe uR uP uM
variable (R : Type uR) [CommRing R]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (M : Type uM) [AddCommGroup M] [Module R M]
theorem projectiveIdealImage_kills_scalar_torsion (r : R) (I : Ideal R)
    (hI : ∀ a : R, r * a = 0 → ∀ i ∈ I, a * i = 0)
    (f : P →ₗ[R] M) (hf : LinearMap.range f ≤ I • (⊤ : Submodule R M))
    (x : P) (hx : r • x = 0) : f x = 0 := by
  have hkill : ∀ a : R, r * a = 0 → I • (⊤ : Submodule R M) ≤
      LinearMap.ker (a • (LinearMap.id : M →ₗ[R] M)) := by
    intro a ha
    apply Submodule.smul_le.mpr
    intro i hi y _
    change a • (i • y) = 0
    rw [smul_smul, hI a ha i hi, zero_smul]
  obtain ⟨s, hs⟩ := (Module.projective_def (R := R) (P := P)).mp inferInstance
  have hsx : r • s x = 0 := by
    rw [← s.map_smul, hx, map_zero]
  have hcoord : ∀ y : P, r * s x y = 0 := by
    intro y
    simpa using! congrArg (fun v : P →₀ R => v y) hsx
  rw [← hs x, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, id_eq]
  apply Finset.sum_eq_zero
  intro y _
  exact hkill (s x y) (hcoord y) (hf (LinearMap.mem_range_self f y))
end VasiuICM
set_option pp.universes true
#check @VasiuICM.projectiveIdealImage_kills_scalar_torsion
#print axioms VasiuICM.projectiveIdealImage_kills_scalar_torsion
