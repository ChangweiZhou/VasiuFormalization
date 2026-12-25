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


/-- The matrix of the reflex-norm action `h(s)` is `adelicActionHom s`. -/
theorem adelicAction_val (P : ModularCMPoint) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ) :
    ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) :
        Matrix.GeneralLinearGroup (Fin 2) FiniteAdeles) : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
      P.adelicActionHom (s : FiniteAdeles ⊗[ℚ] P.E) := by
  rw [ModularCMPoint.adelicAction, MonoidHom.comp_apply]
  erw [MulEquiv.apply_symm_apply]
  rfl

theorem adelicAction_inv_val (P : ModularCMPoint) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ) :
    (((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) FiniteAdeles) : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
      P.adelicActionHom ((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) := by
  rw [← adelicAction_val, map_inv, map_inv]

/-- **CM-2a, rational form.** The lattice `G Ẑ² ∩ ℚ²` read in `E` through the orbit map. -/
theorem orbitMap_mem_rationalAdelicLattice_iff (P : ModularCMPoint) (v₀ : Fin 2 → ℚ)
    (G : FiniteAdeleMatrixGL2) (e : P.E) :
    orbitMap P v₀ e ∈ rationalAdelicLattice G ↔
      ∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
        (adelicOrbit P v₀ (1 ⊗ₜ e)) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  rw [adelicOrbit_one_tmul]
  change (∀ i, latticeAction G (orbitMap P v₀ e) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet) ↔ _
  rw [latticeAction_apply, ← Matrix.GeneralLinearGroup.coe_inv]
  rfl

/-- **CM-2a.** The lattice of `h(s) G` read in `E` is `{e | G⁻¹ h(s⁻¹ (1 ⊗ e)) v₀ ∈ Ẑ²}`,
i.e. the idele `s` acts on the ideal of `G` by `s⁻¹`-twisting. -/
theorem orbitMap_mem_rationalAdelicLattice_adelicAction_iff (P : ModularCMPoint)
    (v₀ : Fin 2 → ℚ) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ) (G : FiniteAdeleMatrixGL2) (e : P.E) :
    orbitMap P v₀ e ∈ rationalAdelicLattice
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G) ↔
      ∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
        (adelicOrbit P v₀ (((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) *
          (1 ⊗ₜ e))) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  rw [orbitMap_mem_rationalAdelicLattice_iff, mul_inv_rev, Units.val_mul,
    ← Matrix.mulVec_mulVec, ← adelicOrbit_mul]
  erw [adelicAction_inv_val P s]

end VasiuICM.CanonicalShimuraModel
