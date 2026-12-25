import RequestProject.Vasiu.CMIdelicLattice

/-!
# The CM lattices as ideals of `E` (CM-2b of the plan for `CMMainTheorem`)

For a CM point `P`, a nonzero `v₀ ∈ ℚ²` and `G ∈ GL₂(𝔸_f)`, the complex lattice
`φ_J(G Ẑ² ∩ ℚ²)` of `CMMainTheorem` is `φ_J(v₀) · ι(𝔞_G)`, where
`𝔞_G = {e ∈ E | G⁻¹ h(1 ⊗ e) v₀ ∈ Ẑ²}`, and the lattice of `h(s) G` is `φ_J(v₀) · ι(𝔞')` with
`𝔞' = {e | G⁻¹ h(s⁻¹ (1 ⊗ e)) v₀ ∈ Ẑ²}`.  This reduces the lattice side of the main theorem to
lattices in `E` and the idele `s⁻¹`.
-/

noncomputable section

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open TensorProduct

/-- The chosen rational basis spans the lattice `G Ẑ² ∩ ℚ²` over `ℤ`. -/
theorem span_rationalAdelicLatticeQBasis (G : FiniteAdeleMatrixGL2) :
    Submodule.span ℤ (Set.range (rationalAdelicLatticeQBasis G)) = rationalAdelicLattice G := by
  have h : Set.range (rationalAdelicLatticeQBasis G) =
      (rationalAdelicLattice G).subtype '' Set.range (rationalAdelicLatticeBasis G) := by
    ext x
    simp [rationalAdelicLatticeQBasis_apply]
  rw [h, Submodule.span_image, (rationalAdelicLatticeBasis G).span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- **CM-2b(i).** For rational `x`, `φ_J(x)` lies in the lattice of `G` iff `x ∈ G Ẑ² ∩ ℚ²`. -/
theorem hodgeVec_mem_latticePair_iff (J : HodgeDomain) (G : FiniteAdeleMatrixGL2)
    (x : Fin 2 → ℚ) :
    hodgeVec J x ∈ (latticePair J G).lattice ↔ x ∈ rationalAdelicLattice G := by
  set b := rationalAdelicLatticeQBasis G
  set y : Fin 2 → ℚ := fun j => b.repr x j with hy
  have hx : ((rationalAdelicLatticeBasisChange G : RationalMatrixGL2) :
      Matrix (Fin 2) (Fin 2) ℚ).mulVec y = x := by
    have hs := b.sum_repr x
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rationalAdelicLatticeBasisChange_apply]
    conv_rhs => rw [← hs]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, b]
    ring
  rw [latticePair, ← hx, mem_hodgePair_lattice_iff, hx, ← span_rationalAdelicLatticeQBasis,
    b.mem_span_iff_repr_mem ℤ]
  constructor
  · rintro ⟨m, n, hm, hn⟩ i
    fin_cases i
    · exact ⟨m, by simpa [y] using hm.symm⟩
    · exact ⟨n, by simpa [y] using hn.symm⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    exact ⟨m, n, by simpa [y] using hm.symm, by simpa [y] using hn.symm⟩

/-- Every point of the lattice of `G` is `φ_J` of a rational vector. -/
theorem exists_hodgeVec_of_mem_latticePair (J : HodgeDomain) (G : FiniteAdeleMatrixGL2)
    {z : ℂ} (hz : z ∈ (latticePair J G).lattice) : ∃ x : Fin 2 → ℚ, hodgeVec J x = z := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine ⟨((rationalAdelicLatticeBasisChange G : RationalMatrixGL2) :
      Matrix (Fin 2) (Fin 2) ℚ).mulVec ![(m : ℚ), (n : ℚ)], ?_⟩
  rw [hodgeVec_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rfl

/-- **CM-2b(ii).** The lattice of `G` is `φ_J(v₀) · ι(𝔞_G)` with
`𝔞_G = {e | G⁻¹ h(1 ⊗ e) v₀ ∈ Ẑ²}`. -/
theorem mem_latticePair_iff_ideal (P : ModularCMPoint) {v₀ : Fin 2 → ℚ} (hv : v₀ ≠ 0)
    (G : FiniteAdeleMatrixGL2) (z : ℂ) :
    z ∈ (latticePair P.J G).lattice ↔
      ∃ e : P.E, (∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
          (adelicOrbit P v₀ (1 ⊗ₜ e)) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet) ∧
        z = P.embedding e * hodgeVec P.J v₀ := by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := exists_hodgeVec_of_mem_latticePair P.J G hz
    refine ⟨(orbitEquiv P hv).symm x, ?_, hodgeVec_eq_embedding_mul P hv x⟩
    rw [← orbitMap_mem_rationalAdelicLattice_iff]
    have hx : orbitMap P v₀ ((orbitEquiv P hv).symm x) = x :=
      (orbitEquiv P hv).apply_symm_apply x
    rw [hx, ← hodgeVec_mem_latticePair_iff]
    exact hz
  · rintro ⟨e, he, rfl⟩
    rw [← orbitMap_mem_rationalAdelicLattice_iff, ← hodgeVec_mem_latticePair_iff] at he
    have h := hodgeVec_eq_embedding_mul P hv (orbitMap P v₀ e)
    have he' : (orbitEquiv P hv).symm (orbitMap P v₀ e) = e :=
      (orbitEquiv P hv).symm_apply_apply e
    rw [he'] at h
    rw [← h]
    exact he

/-- **CM-2b(iii).** The lattice of `h(s) G` is `φ_J(v₀) · ι(𝔞')` with
`𝔞' = {e | G⁻¹ h(s⁻¹ (1 ⊗ e)) v₀ ∈ Ẑ²}`. -/
theorem mem_latticePair_adelicAction_iff_ideal (P : ModularCMPoint) {v₀ : Fin 2 → ℚ}
    (hv : v₀ ≠ 0) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ) (G : FiniteAdeleMatrixGL2) (z : ℂ) :
    z ∈ (latticePair P.J
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G)).lattice ↔
      ∃ e : P.E, (∀ i, ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
          (adelicOrbit P v₀ (((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) *
            (1 ⊗ₜ e))) i ∈ VasiuICM.rationalFiniteAdeleIntegralSet) ∧
        z = P.embedding e * hodgeVec P.J v₀ := by
  rw [mem_latticePair_iff_ideal P hv]
  simp only [← orbitMap_mem_rationalAdelicLattice_iff,
    ← orbitMap_mem_rationalAdelicLattice_adelicAction_iff]

end VasiuICM.CanonicalShimuraModel
