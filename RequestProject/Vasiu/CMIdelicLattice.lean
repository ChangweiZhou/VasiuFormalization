import RequestProject.Vasiu.CMIdealLattice

/-!
# The idelic action on CM lattices (CM-2 of the plan for `CMMainTheorem`)

For a CM point `P` and `v₀ ∈ ℚ²`, the adelic orbit map `𝔸_f ⊗ E → 𝔸_f²`,
`t ↦ h(t) v₀`, intertwines multiplication in `𝔸_f ⊗ E` with the reflex-norm action `h`.
So the lattice `G Ẑ² ∩ ℚ²` read in `E` through `e ↦ action(e) v₀` is
`{e | G⁻¹ h(1 ⊗ e) v₀ ∈ Ẑ²}`, and for `h(s) G` it is `{e | G⁻¹ h(s⁻¹ (1 ⊗ e)) v₀ ∈ Ẑ²}`.
-/

noncomputable section

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open TensorProduct

/-- The adelic orbit map `t ↦ h(t) v₀`. -/
def adelicOrbit (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) (t : FiniteAdeles ⊗[ℚ] P.E) :
    Fin 2 → FiniteAdeles :=
  (P.adelicActionHom t).mulVec (fun i => algebraMap ℚ FiniteAdeles (v₀ i))

theorem adelicOrbit_mul (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) (s t : FiniteAdeles ⊗[ℚ] P.E) :
    (P.adelicActionHom s).mulVec (adelicOrbit P v₀ t) = adelicOrbit P v₀ (s * t) := by
  rw [adelicOrbit, adelicOrbit, Matrix.mulVec_mulVec, map_mul]

theorem adelicActionHom_one_tmul (P : ModularCMPoint) (e : P.E) :
    P.adelicActionHom (1 ⊗ₜ e) = (P.action e).map (algebraMap ℚ FiniteAdeles) := by
  rw [ModularCMPoint.adelicActionHom]
  erw [Algebra.TensorProduct.lift_tmul]
  rw [map_one, one_mul]
  rfl

/-- On `E`, the adelic orbit map is the rational orbit map. -/
theorem adelicOrbit_one_tmul (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) (e : P.E) :
    adelicOrbit P v₀ (1 ⊗ₜ e) = fun i => algebraMap ℚ FiniteAdeles (orbitMap P v₀ e i) := by
  rw [adelicOrbit, adelicActionHom_one_tmul, orbitMap_apply]
  funext i
  exact (RingHom.map_mulVec (algebraMap ℚ FiniteAdeles) (P.action e) v₀ i).symm

end VasiuICM.CanonicalShimuraModel
