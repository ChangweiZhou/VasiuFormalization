import RequestProject.Vasiu.CMLatticeIdeal

/-!
# Ideles that preserve the lattice do not change it (CM-4e (v2), abstract form)

If `h(u)` and `h(u⁻¹)` both map `G Ẑ²` into itself, then the lattice of `h(u) G` read in `E`
(`CMLatticeIdeal.mem_latticePair_adelicAction_iff_ideal`) is the lattice of `G`.
-/

noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open TensorProduct

/-- `t` preserves `G Ẑ²`: `G⁻¹ x ∈ Ẑ² → G⁻¹ h(t) x ∈ Ẑ²`. -/
def PreservesLattice (P : ModularCMPoint) (G : FiniteAdeleMatrixGL2)
    (t : FiniteAdeles ⊗[ℚ] P.E) : Prop :=
  ∀ x : Fin 2 → FiniteAdeles,
    (∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec x i ∈
      VasiuICM.rationalFiniteAdeleIntegralSet) →
    ∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
      ((P.adelicActionHom t).mulVec x) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet

/-- **A lattice-preserving idele does not change the lattice in `E`.** -/
theorem adelicOrbit_inv_mem_iff (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) (G : FiniteAdeleMatrixGL2)
    (u : (FiniteAdeles ⊗[ℚ] P.E)ˣ) (hu : PreservesLattice P G u)
    (hu' : PreservesLattice P G ((u⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E))
    (e : P.E) :
    (∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
        (adelicOrbit P v₀ (((u⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) *
          (1 ⊗ₜ e))) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet) ↔
      ∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
        (adelicOrbit P v₀ (1 ⊗ₜ e)) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  constructor
  · intro h
    have := hu _ h
    rwa [adelicOrbit_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul] at this
  · intro h
    have := hu' _ h
    rwa [adelicOrbit_mul] at this

/-- **The lattice of `h(u) G` is the lattice of `G`** when `h(u)^{±1}` preserve `G Ẑ²`. -/
theorem latticePair_adelicAction_lattice_eq (P : ModularCMPoint) (G : FiniteAdeleMatrixGL2)
    (u : (FiniteAdeles ⊗[ℚ] P.E)ˣ) (hu : PreservesLattice P G u)
    (hu' : PreservesLattice P G ((u⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E)) :
    (latticePair P.J
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction u) * G)).lattice =
      (latticePair P.J G).lattice := by
  obtain ⟨v₀, hv⟩ : ∃ v₀ : Fin 2 → ℚ, v₀ ≠ 0 := ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩
  ext z
  rw [mem_latticePair_adelicAction_iff_ideal P hv, mem_latticePair_iff_ideal P hv]
  simp only [adelicOrbit_inv_mem_iff P v₀ G u hu hu']

end VasiuICM.CanonicalShimuraModel
