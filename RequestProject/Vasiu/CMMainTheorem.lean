import RequestProject.Vasiu.CMPrincipalLattice
import RequestProject.Bridge.CMScalarDiffCoeff
import RequestProject.Bridge.CMSigmaTransfer

/-!
# The main theorem of complex multiplication with level (arbitrary orders and lattices)

Step E of the assembly of `CMMainTheorem`:
Given any `G ∈ GL₂(𝔸_f)` and `G' = h(s) G`, factor `G = q_G * k_G` (`q_G ∈ GL₂(ℚ)`,
`k_G⁻¹ ∈ M₂(Ẑ)`) and clear denominators of `q_G⁻¹ * q₀` by a positive integer `f ≠ 0`, so that
`G₁ := rationalMatrixToFiniteAdeles (f • q₀) = G * M` and `G₁' := h(s) G₁ = G' * M` for an
everywhere-integral matrix `M ∈ GL₂(𝔸_f) ∩ M₂(Ẑ)`. Then `Λ_{G₁} ⊆ Λ_G` and `Λ_{G₁'} ⊆ Λ_{G'}`,
and the quotient isogenies `(π.map σ) ∘ ι₀` and `π'` out of `E_{c₁⁻¹ Λ_{G₁'}}` have identical
kernels and differential pullback `1`, forcing the comparing change of variables `C` to equal `1`.
This transfers the Weierstrass invariants and torsion values with the same scaling constant `c₁`
from `(G₁, G₁')` (`CMPrincipalLattice.cmMainTheorem_scaledPrincipal`) to `(G, G')`.
-/

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

open IsDedekindDomain NumberField TensorProduct WeierstrassCurve
open TauCeti TauCeti.Isogeny

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open VasiuICM.TauCetiBridge

/-! ### Weak-approximation and integral-matrix helpers for `IsLatticeRep` -/

private theorem cm_integralMatrix_mulVec_mem
    (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)
    (hM : ∀ i j, M i j ∈ VasiuICM.rationalFiniteAdeleIntegralSet)
    (v : Fin 2 → RationalFiniteAdeleRing)
    (hv : ∀ j, v j ∈ VasiuICM.rationalFiniteAdeleIntegralSet) :
    ∀ i, M.mulVec v i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem
    (VasiuICM.RationalFiniteAdeleIntegralSet.mul_mem (hM i 0) (hv 0))
    (VasiuICM.RationalFiniteAdeleIntegralSet.mul_mem (hM i 1) (hv 1))

private theorem rightFactor_inv_entry_integral (H : FiniteAdeleMatrixGL2) (i j : Fin 2) :
    ((((rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange H))⁻¹ * H)⁻¹ :
        FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j ∈
      VasiuICM.rationalFiniteAdeleIntegralSet := by
  have heq :
      ((((rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange H))⁻¹ * H)⁻¹ :
          FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
        rationalAdelicLatticeLeftFactor H := by
    rw [mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.coe_mul, Matrix.coe_units_inv]
    rfl
  rw [heq]
  exact rationalAdelicLatticeLeftFactor_entry_integral H i j

private theorem exists_rat_sub_mem_integralSet (a : RationalFiniteAdeleRing) :
    ∃ q : ℚ, algebraMap ℚ RationalFiniteAdeleRing q - a ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  have hS_open : IsOpen VasiuICM.rationalFiniteAdeleIntegralSet := by
    change IsOpen (Set.range VasiuICM.rationalFiniteAdeleIntegralMap)
    exact VasiuICM.rationalFiniteAdeleIntegralMap_isOpenEmbedding.isOpen_range
  let f : RationalFiniteAdeleRing → RationalFiniteAdeleRing := fun x => x - a
  have hf_cont : Continuous f := continuous_id.sub continuous_const
  have hU_open : IsOpen (f ⁻¹' VasiuICM.rationalFiniteAdeleIntegralSet) := hS_open.preimage hf_cont
  have hU_ne : (f ⁻¹' VasiuICM.rationalFiniteAdeleIntegralSet).Nonempty :=
    ⟨a, by simp [f, VasiuICM.RationalFiniteAdeleIntegralSet.zero_mem]⟩
  exact denseRange_rationalFiniteAdele_algebraMap.exists_mem_open hU_open hU_ne

private theorem exists_ratVec_sub_mem_integralSet (y : Fin 2 → RationalFiniteAdeleRing) :
    ∃ v : Fin 2 → ℚ, ∀ i,
      algebraMap ℚ RationalFiniteAdeleRing (v i) - y i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
  obtain ⟨v₀, hv₀⟩ := exists_rat_sub_mem_integralSet (y 0)
  obtain ⟨v₁, hv₁⟩ := exists_rat_sub_mem_integralSet (y 1)
  refine ⟨![v₀, v₁], fun i ↦ ?_⟩
  fin_cases i
  · exact hv₀
  · exact hv₁

/-- Every `H ∈ GL₂(𝔸_f)` and `v ∈ ℚ²` admits a rational representative `r ∈ H (v + Ẑ²)`. -/
private theorem exists_isLatticeRep (H : FiniteAdeleMatrixGL2) (v : Fin 2 → ℚ) :
    ∃ r : Fin 2 → ℚ, IsLatticeRep H v r := by
  set q_H := rationalAdelicLatticeBasisChange H
  set k_H : FiniteAdeleMatrixGL2 := (rationalMatrixToFiniteAdeles q_H)⁻¹ * H
  have hfac : rationalMatrixToFiniteAdeles q_H * k_H = H := by
    dsimp only [k_H]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  set y : Fin 2 → RationalFiniteAdeleRing :=
    (k_H : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
      (fun j => algebraMap ℚ RationalFiniteAdeleRing (v j))
  obtain ⟨u, hu⟩ := exists_ratVec_sub_mem_integralSet y
  set d : Fin 2 → RationalFiniteAdeleRing :=
    fun i => algebraMap ℚ RationalFiniteAdeleRing (u i) - y i
  set w : Fin 2 → RationalFiniteAdeleRing :=
    ((k_H⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec d
  have hw_int : ∀ i, w i ∈ VasiuICM.rationalFiniteAdeleIntegralSet :=
    cm_integralMatrix_mulVec_mem _ (rightFactor_inv_entry_integral H) d hu
  refine ⟨(q_H : Matrix (Fin 2) (Fin 2) ℚ).mulVec u, w, hw_int, ?_⟩
  rw [← hfac, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  have hkw : (k_H : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec w = d := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec]
    have hinv : (k_H : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
        ((k_H⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hinv, Matrix.one_mulVec]
  rw [hkw]
  have hyd : y + d = fun i => algebraMap ℚ RationalFiniteAdeleRing (u i) := by
    funext i; simp [d]
  rw [hyd]
  funext i
  exact RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
    (q_H : Matrix (Fin 2) (Fin 2) ℚ) u i

/-! ### Isogeny kernel and variable-change helpers over `ℂ` -/

private theorem mem_ker_iff_pointMap_eq_zero_complex {W₁ W₂ : WeierstrassCurve.Affine ℂ}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : Isogeny W₁ W₂) (Q : W₁.Point) :
    Affine.Point.equivBaseChangeSelf W₁ Q ∈ ψ.ker ↔ (Hom.ofIsogeny ψ).pointMap Q = 0 := by
  haveI : Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.FunctionField :=
    TauCeti.VeluPointMap.isSeparable_of_degree_ne_zero ψ
      (Nat.cast_ne_zero.mpr ψ.degree_ne_zero)
  rw [ψ.mem_ker_iff_toPointHom_eq_zero Q, Hom.pointMap_ofIsogeny_eq_toPointHom ψ Q]

private theorem card_ker_eq_degree_complex {W₁ W₂ : WeierstrassCurve.Affine ℂ}
    [W₁.IsElliptic] [W₂.IsElliptic] (ψ : Isogeny W₁ W₂) :
    Nat.card ψ.ker = ψ.degree := by
  haveI : Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.FunctionField :=
    TauCeti.VeluPointMap.isSeparable_of_degree_ne_zero ψ
      (Nat.cast_ne_zero.mpr ψ.degree_ne_zero)
  exact ψ.card_ker_eq_degree

private theorem pointMap_variableChangeIsogeny_one_of_eq {W₁ W₂ : WeierstrassCurve ℂ}
    [W₁.IsElliptic] [W₂.IsElliptic] (hW : W₁ = W₂) (P : W₁.toAffine.Point) :
    (Hom.ofIsogeny (variableChangeIsogeny (1 : VariableChange ℂ)
        (by rw [one_smul]; exact hW))).pointMap P =
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW P := by
  subst hW
  rw [variableChangeIsogeny_one, ← Hom.id_def, Hom.id_pointMap]
  rfl

private theorem variableChange_eq_one_of_short_u_eq_one {W₁ W₂ : WeierstrassCurve ℂ}
    (ha₁₁ : W₁.a₁ = 0) (ha₂₁ : W₁.a₂ = 0) (ha₃₁ : W₁.a₃ = 0)
    (ha₁₂ : W₂.a₁ = 0) (ha₂₂ : W₂.a₂ = 0) (ha₃₂ : W₂.a₃ = 0)
    (C : VariableChange ℂ) (hC : C • W₁ = W₂) (hu : (C.u : ℂ) = 1) :
    C = 1 := by
  have hu_unit : C.u = 1 := Units.ext hu
  have h1 := congrArg WeierstrassCurve.a₁ hC
  have h2 := congrArg WeierstrassCurve.a₂ hC
  have h3 := congrArg WeierstrassCurve.a₃ hC
  simp only [WeierstrassCurve.variableChange_def, hu_unit, inv_one, Units.val_one, one_pow,
    one_mul, ha₁₁, ha₂₁, ha₃₁, ha₁₂, ha₂₂, ha₃₂] at h1 h2 h3
  have hs : C.s = 0 := by linear_combination (1 / 2 : ℂ) * h1
  rw [hs] at h2
  have hr : C.r = 0 := by linear_combination (1 / 3 : ℂ) * h2
  have ht : C.t = 0 := by linear_combination (1 / 2 : ℂ) * h3
  cases C
  simp only [VariableChange.one_def, VariableChange.mk.injEq] at hu_unit hr hs ht ⊢
  exact ⟨hu_unit, hr, hs, ht⟩

/-! ### Step E: Full `CMMainTheorem` -/

/-- **The main theorem of complex multiplication with level**, unconditional for all special points,
ideles, and lattices `G ∈ GL₂(𝔸_f)`. -/
theorem cmMainTheorem : CMMainTheorem := by
  classical
  intro P j hj τ σ hσ s hs G G'
  -- Step A: Quadratic `ℤ`-power basis of `𝓞 P.E`.
  obtain ⟨e_nr, he_nr⟩ := P.exists_not_mem_range
  obtain ⟨pb, b, c_int, hdim, hb0, hdisc, hθgen⟩ :=
    QuadraticPowerBasis.exists_powerBasis_quadratic P.E P.finrank_eq P.embedding
      ⟨e_nr, P.embedding_not_real he_nr⟩
  set q₀ := principalQMatrix P pb hdim
  -- Factor `G = q_G * k_G` (`k_G⁻¹ ∈ M₂(Ẑ)`) and clear denominators of `q_G⁻¹ * q₀`.
  set q_G := rationalAdelicLatticeBasisChange G
  set k_G : FiniteAdeleMatrixGL2 := (rationalMatrixToFiniteAdeles q_G)⁻¹ * G
  have hG_fac : rationalMatrixToFiniteAdeles q_G * k_G = G := by
    dsimp only [k_G]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  set R_mat : Matrix (Fin 2) (Fin 2) ℚ :=
    ((q_G⁻¹ * q₀ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ)
  set f : ℕ := (R_mat 0 0).den * (R_mat 0 1).den * (R_mat 1 0).den * (R_mat 1 1).den
  have hf : f ≠ 0 :=
    Nat.mul_ne_zero
      (Nat.mul_ne_zero (Nat.mul_ne_zero (R_mat 0 0).den_ne_zero (R_mat 0 1).den_ne_zero)
        (R_mat 1 0).den_ne_zero)
      (R_mat 1 1).den_ne_zero
  set f_Q : ℚˣ := Units.mk0 (f : ℚ) (Nat.cast_ne_zero.mpr hf)
  set q₁ : RationalMatrixGL2 := rationalScalarGL2 f_Q * q₀
  set G₁ : FiniteAdeleMatrixGL2 := rationalMatrixToFiniteAdeles q₁
  set hs_mat := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s)
  set G₁' : FiniteAdeleMatrixGL2 := hs_mat * G₁
  -- Step D on `(G₁, G₁')` yields a constant `c₁ ≠ 0`.
  obtain ⟨c₁, hc₁, hg2_1, hg3_1, htor_1⟩ :=
    cmMainTheorem_scaledPrincipal P pb hdim hb0 hdisc hθgen j hj τ σ hσ s hs f hf
  change σ (latticePair P.J G₁).g₂ = c₁ ^ 4 * (latticePair P.J G₁').g₂ at hg2_1
  change σ (latticePair P.J G₁).g₃ = c₁ ^ 6 * (latticePair P.J G₁').g₃ at hg3_1
  -- Integral transition matrix `M_gl2` with `G * M_gl2 = G₁` and `G' * M_gl2 = G₁'`.
  set M_gl2 : FiniteAdeleMatrixGL2 := k_G⁻¹ * rationalMatrixToFiniteAdeles (q_G⁻¹ * q₁)
  have hGM : G * M_gl2 = G₁ := by
    dsimp only [M_gl2, G₁]
    rw [← hG_fac, mul_assoc (rationalMatrixToFiniteAdeles q_G), ← mul_assoc k_G,
      mul_inv_cancel, one_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  have hG'M : G' * M_gl2 = G₁' := by
    dsimp only [G', G₁']
    rw [mul_assoc, hGM]
  have hR_int : ∀ i l : Fin 2,
      (((rationalMatrixToFiniteAdeles (q_G⁻¹ * q₁) : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i l) ∈
        VasiuICM.rationalFiniteAdeleIntegralSet := by
    intro i l
    have hentry : ((q_G⁻¹ * q₁ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) i l =
        R_mat i l * (f : ℚ) := by
      have hcomm : (rationalScalarGL2 f_Q : Matrix (Fin 2) (Fin 2) ℚ) * (q₀ : Matrix (Fin 2) (Fin 2) ℚ) =
          (q₀ : Matrix (Fin 2) (Fin 2) ℚ) * (rationalScalarGL2 f_Q : Matrix (Fin 2) (Fin 2) ℚ) :=
        (Algebra.commute_algebraMap_left (f : ℚ) _).eq
      have hq₁_comm : ((q_G⁻¹ * q₁ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) =
          R_mat * (rationalScalarGL2 f_Q : Matrix (Fin 2) (Fin 2) ℚ) := by
        dsimp only [q₁, R_mat]
        simp only [Matrix.GeneralLinearGroup.coe_mul]
        rw [mul_assoc, hcomm, ← mul_assoc]
      rw [hq₁_comm, rationalScalarGL2_val, Matrix.algebraMap_eq_diagonal, Matrix.mul_diagonal]
      rfl
    have hden_dvd : (R_mat i l).den ∣ f := by
      fin_cases i <;> fin_cases l
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    obtain ⟨z_il, hz_il⟩ := exists_int_eq_mul_of_den_dvd (R_mat i l) hden_dvd
    change algebraMap ℚ RationalFiniteAdeleRing
      (((q_G⁻¹ * q₁ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) i l) ∈ _
    rw [hentry, ← hz_il]
    have hcast : algebraMap ℚ RationalFiniteAdeleRing (z_il : ℚ) = (z_il : RationalFiniteAdeleRing) :=
      map_intCast (algebraMap ℚ RationalFiniteAdeleRing) z_il
    rw [hcast]
    exact intCast_mem_integralSet z_il
  have hM_int : ∀ i l : Fin 2,
      (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i l ∈
        VasiuICM.rationalFiniteAdeleIntegralSet := by
    intro i l
    dsimp only [M_gl2]
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem
      (VasiuICM.RationalFiniteAdeleIntegralSet.mul_mem
        (rightFactor_inv_entry_integral G i 0) (hR_int 0 l))
      (VasiuICM.RationalFiniteAdeleIntegralSet.mul_mem
        (rightFactor_inv_entry_integral G i 1) (hR_int 1 l))
  -- Sublattice inclusions `L₁.lattice ≤ L.lattice` and `L₁'.lattice ≤ L'.lattice`.
  set L := latticePair P.J G
  set L' := latticePair P.J G'
  set L₁ := latticePair P.J G₁
  set L₁' := latticePair P.J G₁'
  have hlat_sub_rat : ∀ (H H₁ : FiniteAdeleMatrixGL2), H * M_gl2 = H₁ →
      rationalAdelicLattice H₁ ≤ rationalAdelicLattice H := by
    intro H H₁ hHM x hx
    rw [cm_rationalAdelicLattice_mem_iff] at hx ⊢
    have hinv_gl2 : H⁻¹ = M_gl2 * H₁⁻¹ := by
      rw [← hHM, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have hinv_eq : ((H⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) =
        (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          ((H₁⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) := by
      rw [hinv_gl2, Matrix.GeneralLinearGroup.coe_mul]
    rw [hinv_eq, ← Matrix.mulVec_mulVec]
    exact cm_integralMatrix_mulVec_mem _ hM_int _ hx
  have hL₁_le_L : L₁.lattice ≤ L.lattice := by
    intro z hz
    obtain ⟨x, rfl⟩ := exists_hodgeVec_of_mem_latticePair P.J G₁ hz
    rw [hodgeVec_mem_latticePair_iff] at hz ⊢
    exact hlat_sub_rat G G₁ hGM hz
  have hL₁'_le_L' : L₁'.lattice ≤ L'.lattice := by
    intro z hz
    obtain ⟨x, rfl⟩ := exists_hodgeVec_of_mem_latticePair P.J G₁' hz
    rw [hodgeVec_mem_latticePair_iff] at hz ⊢
    exact hlat_sub_rat G' G₁' hG'M hz
  -- Rescale `L₁'` and `L'` by `u_c = c₁⁻¹` so `L₁.weierstrassCurve.map σ = L₁'_sc.weierstrassCurve`.
  set u_c : ℂˣ := (Units.mk0 c₁ hc₁)⁻¹
  have hu_c_val : (u_c : ℂ) = c₁⁻¹ := rfl
  set L₁'_sc : PeriodPair := u_c • L₁'
  set L'_sc : PeriodPair := u_c • L'
  have hW₁ : L₁.weierstrassCurve.map (σ : ℂ →+* ℂ) = L₁'_sc.weierstrassCurve := by
    ext
    · simp [PeriodPair.weierstrassCurve_a₁]
    · simp [PeriodPair.weierstrassCurve_a₂]
    · simp [PeriodPair.weierstrassCurve_a₃]
    · simp only [WeierstrassCurve.map_a₄, PeriodPair.weierstrassCurve_a₄, map_neg, map_div₀,
        map_ofNat, RingHom.coe_coe, hg2_1, L₁'_sc, PeriodPair.g₂_smul, hu_c_val]
      field_simp [hc₁]
    · simp only [WeierstrassCurve.map_a₆, PeriodPair.weierstrassCurve_a₆, map_neg, map_div₀,
        map_ofNat, RingHom.coe_coe, hg3_1, L₁'_sc, PeriodPair.g₃_smul, hu_c_val]
      field_simp [hc₁]
  have h_sub₁ : ∀ z ∈ L₁.lattice, ((1 : ℂˣ) : ℂ) * z ∈ L.lattice := fun z hz ↦ by
    rw [Units.val_one, one_mul]; exact hL₁_le_L hz
  have h_sub₁' : ∀ z ∈ L₁'_sc.lattice, ((1 : ℂˣ) : ℂ) * z ∈ L'_sc.lattice := fun z hz ↦ by
    rw [Units.val_one, one_mul]
    obtain ⟨w, hw, rfl⟩ := cm_mem_lattice_smul_iff.mp hz
    exact cm_mem_lattice_smul_iff.mpr ⟨w, hL₁'_le_L' hw, rfl⟩
  -- Every rational vector `r_vec` represents `G₁ (q₁⁻¹ r_vec)`, and compatible reps differ by `L'`.
  have hrep_G₁_self : ∀ r_vec : Fin 2 → ℚ,
      IsLatticeRep G₁ (((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec) r_vec := by
    intro r_vec
    refine ⟨0, fun _ ↦ VasiuICM.RationalFiniteAdeleIntegralSet.zero_mem, ?_⟩
    rw [add_zero]
    have hq₁_inv : (q₁ : Matrix (Fin 2) (Fin 2) ℚ).mulVec
        (((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec) = r_vec := by
      rw [Matrix.mulVec_mulVec]
      have : (q₁ : Matrix (Fin 2) (Fin 2) ℚ) *
          ((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
      rw [this, Matrix.one_mulVec]
    conv_lhs => rw [← hq₁_inv]
    funext i
    exact RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
      (q₁ : Matrix (Fin 2) (Fin 2) ℚ) _ i
  have hrep_compat_L' : ∀ (v_vec r_vec r'_vec r₁' : Fin 2 → ℚ),
      IsLatticeRep G v_vec r_vec → IsLatticeRep G' v_vec r'_vec →
      IsLatticeRep G₁'
        (((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec) r₁' →
      hodgeVec P.J r₁' - hodgeVec P.J r'_vec ∈ L'.lattice := by
    intro v_vec r_vec r'_vec r₁' ⟨w, hw, hr_eq⟩ ⟨w', hw', hr'_eq⟩ ⟨w₁', hw₁', hr₁'_eq⟩
    have hhodge_sub : hodgeVec P.J r₁' - hodgeVec P.J r'_vec = hodgeVec P.J (r₁' - r'_vec) := by
      simp only [hodgeVec, hodgeVecR, Pi.sub_apply, Rat.cast_sub, Complex.ofReal_sub]
      ring
    rw [hhodge_sub, hodgeVec_mem_latticePair_iff, cm_rationalAdelicLattice_mem_iff]
    set v₁ : Fin 2 → ℚ := ((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec
    have hG₁_v₁ : (G₁ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
        (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) =
        fun i => algebraMap ℚ RationalFiniteAdeleRing (r_vec i) := by
      have hq : (q₁ : Matrix (Fin 2) (Fin 2) ℚ).mulVec v₁ = r_vec := by
        dsimp only [v₁]
        rw [Matrix.mulVec_mulVec]
        have : (q₁ : Matrix (Fin 2) (Fin 2) ℚ) *
            ((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
        rw [this, Matrix.one_mulVec]
      funext i
      rw [← hq]
      exact (RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
        (q₁ : Matrix (Fin 2) (Fin 2) ℚ) v₁ i).symm
    have hMv₁ : (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
        (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) =
        (fun i => algebraMap ℚ RationalFiniteAdeleRing (v_vec i)) + w := by
      have h1 : (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
          ((M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
            (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i))) =
          (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
            ((fun i => algebraMap ℚ RationalFiniteAdeleRing (v_vec i)) + w) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, hGM, hG₁_v₁, hr_eq]
      have h2 := congrArg (((G⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec) h1
      have hinvG : ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
          (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
      simp only [Matrix.mulVec_mulVec, ← mul_assoc, hinvG, Matrix.one_mul, Matrix.one_mulVec] at h2
      exact h2
    have hdiff_vec : rationalVectorToFiniteAdeles (r₁' - r'_vec) =
        (G' : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
          (w + (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec w₁' - w') := by
      have hvec_sub : rationalVectorToFiniteAdeles (r₁' - r'_vec) =
          (fun i => algebraMap ℚ RationalFiniteAdeleRing (r₁' i)) -
            (fun i => algebraMap ℚ RationalFiniteAdeleRing (r'_vec i)) := by
        funext i
        change algebraMap ℚ RationalFiniteAdeleRing (r₁' i - r'_vec i) = _
        exact map_sub _ _ _
      rw [hvec_sub, hr₁'_eq, hr'_eq, ← hG'M, Matrix.GeneralLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hMv₁, ← Matrix.mulVec_sub]
      congr 1
      abel
    rw [hdiff_vec, Matrix.mulVec_mulVec]
    have hinvG' : ((G'⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
        (G' : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hinvG', Matrix.one_mulVec]
    have hMw₁' := cm_integralMatrix_mulVec_mem _ hM_int w₁' hw₁'
    intro i
    have hadd := VasiuICM.RationalFiniteAdeleIntegralSet.add_mem (hw i) (hMw₁' i)
    have hneg : -w' i = (-1 : ℤ) • w' i := by simp
    rw [Pi.sub_apply, sub_eq_add_neg, Pi.add_apply, hneg]
    exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem hadd
      (integralAdeleVectorSubmodule.smul_mem (-1 : ℤ) hw' i)
  -- Point-level transport from `L₁` to `L₁'_sc` via `htor_1`.
  have hpt_G₁ : ∀ (v₁ r₁ r₁' : Fin 2 → ℚ),
      IsLatticeRep G₁ v₁ r₁ → IsLatticeRep G₁' v₁ r₁' →
      hodgeVec P.J r₁ ∉ L₁.lattice →
      AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁
        ((L₁.weierstrassPoint (hodgeVec P.J r₁)).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective) =
      L₁'_sc.weierstrassPoint ((u_c : ℂ) * hodgeVec P.J r₁') := by
    intro v₁ r₁ r₁' hr₁ hr₁' hnot₁
    obtain ⟨hwp₁, hdwp₁⟩ := htor_1 v₁ r₁ r₁' hr₁ hr₁' hnot₁
    change σ (L₁.weierstrassP _) = c₁ ^ 2 * L₁'.weierstrassP _ at hwp₁
    change σ (L₁.derivWeierstrassP _) = c₁ ^ 3 * L₁'.derivWeierstrassP _ at hdwp₁
    rw [L₁.weierstrassPoint_of_notMem hnot₁, Affine.Point.mapAlong_some,
      AddEquiv.cast_apply, Affine.Point.cast_some hW₁]
    have hnot₁' : (u_c : ℂ) * hodgeVec P.J r₁' ∉ L₁'_sc.lattice := by
      intro hmem
      have hr₁'_lat : hodgeVec P.J r₁' ∈ L₁'.lattice :=
        cm_mul_mem_lattice_smul_iff.mp hmem
      have hr₁'_rat : r₁' ∈ rationalAdelicLattice G₁' :=
        (hodgeVec_mem_latticePair_iff P.J G₁' r₁').mp hr₁'_lat
      obtain ⟨w₁, hw₁, hr₁_eq⟩ := hr₁
      obtain ⟨w₁', hw₁', hr₁'_eq⟩ := hr₁'
      have hv₁_int : ∀ i, algebraMap ℚ RationalFiniteAdeleRing (v₁ i) ∈
          VasiuICM.rationalFiniteAdeleIntegralSet := by
        have hG₁'_inv_r₁' := (cm_rationalAdelicLattice_mem_iff G₁' r₁').mp hr₁'_rat
        have heq_vw : (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) + w₁' =
            ((G₁'⁻¹ : FiniteAdeleMatrixGL2) :
              Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
                (rationalVectorToFiniteAdeles r₁') := by
          have h1 : rationalVectorToFiniteAdeles r₁' =
              fun i => algebraMap ℚ RationalFiniteAdeleRing (r₁' i) := rfl
          rw [h1, hr₁'_eq, Matrix.mulVec_mulVec]
          have hinv : ((G₁'⁻¹ : FiniteAdeleMatrixGL2) :
              Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
              (G₁' : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.GeneralLinearGroup.coe_one]
          rw [hinv, Matrix.one_mulVec]
        intro i
        have hi := hG₁'_inv_r₁' i
        rw [← heq_vw, Pi.add_apply] at hi
        have hsub : algebraMap ℚ RationalFiniteAdeleRing (v₁ i) =
            (algebraMap ℚ RationalFiniteAdeleRing (v₁ i) + w₁' i) + (-1 : ℤ) • w₁' i := by
          simp
        rw [hsub]
        exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem hi
          (integralAdeleVectorSubmodule.smul_mem (-1 : ℤ) hw₁' i)
      apply hnot₁
      rw [hodgeVec_mem_latticePair_iff, cm_rationalAdelicLattice_mem_iff]
      have heq_r₁ : ((G₁⁻¹ : FiniteAdeleMatrixGL2) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
            (rationalVectorToFiniteAdeles r₁) =
          (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) + w₁ := by
        have h1 : rationalVectorToFiniteAdeles r₁ =
            fun i => algebraMap ℚ RationalFiniteAdeleRing (r₁ i) := rfl
        rw [h1, hr₁_eq, Matrix.mulVec_mulVec]
        have hinv : ((G₁⁻¹ : FiniteAdeleMatrixGL2) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
            (G₁ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
        rw [hinv, Matrix.one_mulVec]
      rw [heq_r₁]
      intro i
      exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem (hv₁_int i) (hw₁ i)
    rw [L₁'_sc.weierstrassPoint_of_notMem hnot₁']
    simp only [Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · rw [RingHom.coe_coe, hwp₁, PeriodPair.weierstrassP_smul, hu_c_val]
      field_simp [hc₁]
    · rw [RingHom.coe_coe, map_div₀, map_ofNat, hdwp₁, PeriodPair.derivWeierstrassP_smul, hu_c_val]
      field_simp [hc₁]
  -- Define the quotient isogenies `π_σ` and `π'` out of `L₁'_sc.weierstrassCurve`.
  let π : Isogeny L₁.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
    AnalyticCM.scalarIsogeny 1 h_sub₁
  let ι₀ : Isogeny L₁'_sc.weierstrassCurve.toAffine
      (L₁.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine :=
    variableChangeIsogeny (1 : VariableChange ℂ) (by rw [one_smul]; exact hW₁.symm)
  let π_σ : Isogeny L₁'_sc.weierstrassCurve.toAffine
      (L.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine :=
    (π.map (σ : ℂ →+* ℂ)).comp ι₀
  let π' : Isogeny L₁'_sc.weierstrassCurve.toAffine L'_sc.weierstrassCurve.toAffine :=
    AnalyticCM.scalarIsogeny 1 h_sub₁'
  -- Compute `(Hom.ofIsogeny π_σ).pointMap` on points transported from `L₁`.
  have hπ_σ_pointMap : ∀ P₁ : L₁.weierstrassCurve.toAffine.Point,
      (Hom.ofIsogeny π_σ).pointMap
        (AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁
          (P₁.mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective)) =
      ((Hom.ofIsogeny π).pointMap P₁).mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective := by
    intro P₁
    dsimp only [π_σ, ι₀]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      pointMap_variableChangeIsogeny_one_of_eq hW₁.symm]
    have hcast_cancel :
        AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁.symm
          (AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁
            (P₁.mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective)) =
        P₁.mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective := by
      rw [SigmaTransfer.cast_cast hW₁ hW₁.symm rfl]
      rfl
    rw [hcast_cancel, ← Hom.ofIsogeny_map, Hom.pointMap_map]
  -- Prove `π_σ.ker = π'.ker`.
  have hker_eq : π_σ.ker = π'.ker := by
    ext P_base
    obtain ⟨Q, rfl⟩ := (Affine.Point.equivBaseChangeSelf L₁'_sc.weierstrassCurve.toAffine).surjective P_base
    rw [mem_ker_iff_pointMap_eq_zero_complex, mem_ker_iff_pointMap_eq_zero_complex]
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    constructor
    · intro hker_σ
      -- Invert `AddEquiv.cast hW₁ ∘ mapAlong σ` on `Q`.
      set Q_map : (L₁.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine.Point :=
        AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁.symm Q
      have hmap_inv : (L₁.weierstrassCurve.map (σ : ℂ →+* ℂ)).map (σ.symm : ℂ →+* ℂ) =
          L₁.weierstrassCurve := by
        rw [WeierstrassCurve.map_map]
        have : (σ.symm : ℂ →+* ℂ).comp (σ : ℂ →+* ℂ) = RingHom.id ℂ :=
          RingHom.ext fun z ↦ σ.symm_apply_apply z
        rw [this, WeierstrassCurve.map_id]
      set P₁ : L₁.weierstrassCurve.toAffine.Point :=
        AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hmap_inv
          (Q_map.mapAlong (σ.symm : ℂ →+* ℂ) (σ.symm : ℂ →+* ℂ).injective)
      have hP₁_to_Q :
          AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁
            (P₁.mapAlong (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective) = Q := by
        have hQ_back : AddEquiv.cast (M := fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW₁ Q_map = Q := by
          dsimp only [Q_map]
          rw [SigmaTransfer.cast_cast hW₁.symm hW₁ rfl]
          rfl
        rw [← hQ_back]
        congr 1
        dsimp only [P₁]
        rcases Q_map with _ | ⟨x, y, h⟩
        · exact absurd (hQ_back.symm.trans (map_zero _)) hQ0
        · rw [Affine.Point.mapAlong_some, AddEquiv.cast_apply, Affine.Point.cast_some hmap_inv,
            Affine.Point.mapAlong_some]
          simp only [RingHom.coe_coe, σ.apply_symm_apply]
      rw [← hP₁_to_Q, hπ_σ_pointMap] at hker_σ
      have hπP₁ : (Hom.ofIsogeny π).pointMap P₁ = 0 :=
        Affine.Point.mapAlong_injective (σ : ℂ →+* ℂ) (σ : ℂ →+* ℂ).injective
          (by rwa [Affine.Point.mapAlong_zero])
      obtain ⟨z₁, hz₁_eq⟩ := L₁.weierstrassPoint_surjective P₁
      rw [← hz₁_eq] at hπP₁ hP₁_to_Q
      have hz₁_notMem : z₁ ∉ L₁.lattice := by
        intro hmem
        apply hQ0
        rw [← hP₁_to_Q, L₁.weierstrassPoint_of_mem hmem, Affine.Point.mapAlong_zero, map_zero]
      dsimp only [π] at hπP₁
      rw [AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint, Units.val_one, one_mul,
        L.weierstrassPoint_eq_zero_iff] at hπP₁
      obtain ⟨r_vec, hr_z₁⟩ := exists_hodgeVec_of_mem_latticePair P.J G hπP₁
      rw [← hr_z₁] at hz₁_notMem hπP₁ hP₁_to_Q
      have hr_rat : r_vec ∈ rationalAdelicLattice G :=
        (hodgeVec_mem_latticePair_iff P.J G r_vec).mp hπP₁
      have hr_rep_G : IsLatticeRep G 0 r_vec := by
        refine ⟨latticeAction G r_vec, ?_, ?_⟩
        · rw [cm_latticeAction_apply]
          exact (cm_rationalAdelicLattice_mem_iff G r_vec).mp hr_rat
        have h0_vec : (fun i : Fin 2 => algebraMap ℚ RationalFiniteAdeleRing ((0 : Fin 2 → ℚ) i)) +
            latticeAction G r_vec =
            ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
              (rationalVectorToFiniteAdeles r_vec) := by
          rw [cm_latticeAction_apply]; funext i; simp
        rw [h0_vec, Matrix.mulVec_mulVec]
        have hinv : (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
            ((G⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
        rw [hinv, Matrix.one_mulVec]
        rfl
      have hr'_rep_0 : IsLatticeRep G' 0 0 :=
        ⟨0, fun _ ↦ VasiuICM.RationalFiniteAdeleIntegralSet.zero_mem, by funext i; fin_cases i <;> simp⟩
      set v₁ := ((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec
      obtain ⟨r₁', hr₁'_rep⟩ := exists_isLatticeRep G₁' v₁
      have hr₁'_mem : hodgeVec P.J r₁' ∈ L'.lattice := by
        have hsub := hrep_compat_L' 0 r_vec 0 r₁' hr_rep_G hr'_rep_0 hr₁'_rep
        have h0 : hodgeVec P.J 0 = 0 := by simp [hodgeVec, hodgeVecR]
        rwa [h0, sub_zero] at hsub
      have hQ_eq : Q = L₁'_sc.weierstrassPoint ((u_c : ℂ) * hodgeVec P.J r₁') := by
        rw [← hP₁_to_Q]
        exact hpt_G₁ v₁ r_vec r₁' (hrep_G₁_self r_vec) hr₁'_rep hz₁_notMem
      rw [hQ_eq]
      dsimp only [π']
      rw [AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint, Units.val_one, one_mul,
        L'_sc.weierstrassPoint_eq_zero_iff]
      exact cm_mul_mem_lattice_smul_iff.mpr hr₁'_mem
    · intro hker_'
      obtain ⟨w₁', hw₁'_eq⟩ := L₁'_sc.weierstrassPoint_surjective Q
      set z' : ℂ := ((u_c⁻¹ : ℂˣ) : ℂ) * w₁'
      have hw₁'_z' : w₁' = (u_c : ℂ) * z' := by
        dsimp only [z']
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [hw₁'_z'] at hw₁'_eq
      rw [← hw₁'_eq] at hker_' hQ0
      have hz'_notMem₁' : z' ∉ L₁'.lattice := by
        intro hmem
        apply hQ0
        rw [L₁'_sc.weierstrassPoint_of_mem (cm_mul_mem_lattice_smul_iff.mpr hmem)]
      dsimp only [π'] at hker_'
      rw [AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint, Units.val_one, one_mul,
        L'_sc.weierstrassPoint_eq_zero_iff, cm_mul_mem_lattice_smul_iff] at hker_'
      obtain ⟨r'_vec, hr'_z'⟩ := exists_hodgeVec_of_mem_latticePair P.J G' hker_'
      rw [← hr'_z'] at hz'_notMem₁' hker_' hw₁'_eq
      have hr'_rat : r'_vec ∈ rationalAdelicLattice G' :=
        (hodgeVec_mem_latticePair_iff P.J G' r'_vec).mp hker_'
      -- Pick `v₁ ∈ ℚ²` approximating `G₁'⁻¹ r'_vec` within `Ẑ²`.
      set y_ad : Fin 2 → RationalFiniteAdeleRing :=
        ((G₁'⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
          (rationalVectorToFiniteAdeles r'_vec)
      obtain ⟨v₁, hv₁_approx⟩ := exists_ratVec_sub_mem_integralSet y_ad
      have hr'_rep_G₁' : IsLatticeRep G₁' v₁ r'_vec := by
        set w₁' : Fin 2 → RationalFiniteAdeleRing :=
          fun i => y_ad i - algebraMap ℚ RationalFiniteAdeleRing (v₁ i)
        have hw₁'_int : ∀ i, w₁' i ∈ VasiuICM.rationalFiniteAdeleIntegralSet := by
          intro i
          have hneg : w₁' i = (-1 : ℤ) • (algebraMap ℚ RationalFiniteAdeleRing (v₁ i) - y_ad i) := by
            dsimp only [w₁']; simp
          rw [hneg]
          exact integralAdeleVectorSubmodule.smul_mem (-1 : ℤ) hv₁_approx i
        refine ⟨w₁', hw₁'_int, ?_⟩
        have hsum : (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) + w₁' = y_ad := by
          funext i; simp [w₁']
        rw [hsum]
        dsimp only [y_ad]
        rw [Matrix.mulVec_mulVec]
        have hinv : (G₁' : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
            ((G₁'⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
        rw [hinv, Matrix.one_mulVec]
        rfl
      set r_vec : Fin 2 → ℚ := (q₁ : Matrix (Fin 2) (Fin 2) ℚ).mulVec v₁
      have hr_rep_G₁ : IsLatticeRep G₁ v₁ r_vec := by
        refine ⟨0, fun _ ↦ VasiuICM.RationalFiniteAdeleIntegralSet.zero_mem, ?_⟩
        rw [add_zero]
        funext i
        exact RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
          (q₁ : Matrix (Fin 2) (Fin 2) ℚ) v₁ i
      have hr_mem_G : r_vec ∈ rationalAdelicLattice G := by
        rw [cm_rationalAdelicLattice_mem_iff]
        have hG_inv_r : ((G⁻¹ : FiniteAdeleMatrixGL2) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
              (rationalVectorToFiniteAdeles r_vec) =
            (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
              (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) := by
          have hr_ad : rationalVectorToFiniteAdeles r_vec =
              (G₁ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
                (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) := by
            funext i
            exact RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
              (q₁ : Matrix (Fin 2) (Fin 2) ℚ) v₁ i
          rw [hr_ad, ← hGM, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
          have hinv : ((G⁻¹ : FiniteAdeleMatrixGL2) :
              Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
              (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.GeneralLinearGroup.coe_one]
          rw [hinv, Matrix.one_mulVec]
        rw [hG_inv_r]
        have hMy : (M_gl2 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec y_ad =
            ((G'⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
              (rationalVectorToFiniteAdeles r'_vec) := by
          have hMy_gl2 : M_gl2 * G₁'⁻¹ = G'⁻¹ := by
            rw [← hG'M, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
          dsimp only [y_ad]
          rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, hMy_gl2]
        have hsplit : (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) =
            y_ad + (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i) - y_ad i) := by
          funext i; simp
        rw [hsplit, Matrix.mulVec_add, hMy]
        have h1 := (cm_rationalAdelicLattice_mem_iff G' r'_vec).mp hr'_rat
        have h2 := cm_integralMatrix_mulVec_mem _ hM_int _ hv₁_approx
        intro i
        exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem (h1 i) (h2 i)
      have hr_notMem₁ : hodgeVec P.J r_vec ∉ L₁.lattice := by
        intro hmem₁
        apply hz'_notMem₁'
        rw [hodgeVec_mem_latticePair_iff, cm_rationalAdelicLattice_mem_iff]
        have hr_rat₁ := (cm_rationalAdelicLattice_mem_iff G₁ r_vec).mp
          ((hodgeVec_mem_latticePair_iff P.J G₁ r_vec).mp hmem₁)
        have hv₁_int : ∀ i, algebraMap ℚ RationalFiniteAdeleRing (v₁ i) ∈
            VasiuICM.rationalFiniteAdeleIntegralSet := by
          have hr_ad : ((G₁⁻¹ : FiniteAdeleMatrixGL2) :
              Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
                (rationalVectorToFiniteAdeles r_vec) =
              fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i) := by
            have h1 : rationalVectorToFiniteAdeles r_vec =
                (G₁ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
                  (fun i => algebraMap ℚ RationalFiniteAdeleRing (v₁ i)) := by
              funext i
              exact RingHom.map_mulVec (algebraMap ℚ RationalFiniteAdeleRing)
                (q₁ : Matrix (Fin 2) (Fin 2) ℚ) v₁ i
            rw [h1, Matrix.mulVec_mulVec]
            have hinv : ((G₁⁻¹ : FiniteAdeleMatrixGL2) :
                Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
                (G₁ : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.GeneralLinearGroup.coe_one]
            rw [hinv, Matrix.one_mulVec]
          rwa [hr_ad] at hr_rat₁
        intro i
        change y_ad i ∈ VasiuICM.rationalFiniteAdeleIntegralSet
        have hy_split : y_ad i = algebraMap ℚ RationalFiniteAdeleRing (v₁ i) +
            (-1 : ℤ) • (algebraMap ℚ RationalFiniteAdeleRing (v₁ i) - y_ad i) := by
          simp
        rw [hy_split]
        exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem (hv₁_int i)
          (integralAdeleVectorSubmodule.smul_mem (-1 : ℤ) hv₁_approx i)
      have hQ_pt := hpt_G₁ v₁ r_vec r'_vec hr_rep_G₁ hr'_rep_G₁' hr_notMem₁
      rw [← hw₁'_eq, ← hQ_pt, hπ_σ_pointMap]
      have hπ_zero : (Hom.ofIsogeny π).pointMap (L₁.weierstrassPoint (hodgeVec P.J r_vec)) = 0 := by
        dsimp only [π]
        rw [AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint, Units.val_one, one_mul,
          L.weierstrassPoint_eq_zero_iff, hodgeVec_mem_latticePair_iff]
        exact hr_mem_G
      rw [hπ_zero, Affine.Point.mapAlong_zero]
  -- Two isogenies with the same kernel differ by a unique change of variables `C`.
  obtain ⟨C, ⟨hC, hC_comp⟩, -⟩ :=
    existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (card_ker_eq_degree_complex π_σ) (card_ker_eq_degree_complex π') hker_eq
  -- Compare pullback differentials to force `(C.u : ℂ) = 1`, hence `C = 1`.
  have hπ_diff : π.pullbackDifferential (Affine.invariantDifferential L.weierstrassCurve.toAffine) =
      (1 : ℂ) • Affine.invariantDifferential L₁.weierstrassCurve.toAffine := by
    simpa [π] using ScalarDiffCoeff.pullbackDifferential_scalarIsogeny 1 h_sub₁
  have hπ_map_diff :
      (π.map (σ : ℂ →+* ℂ)).pullbackDifferential
          (Affine.invariantDifferential (L.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine) =
        (1 : ℂ) • Affine.invariantDifferential (L₁.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine := by
    have h := Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul π (σ : ℂ →+* ℂ) hπ_diff
    simpa using h
  have hπ'_diff : π'.pullbackDifferential (Affine.invariantDifferential L'_sc.weierstrassCurve.toAffine) =
      (1 : ℂ) • Affine.invariantDifferential L₁'_sc.weierstrassCurve.toAffine := by
    simpa [π'] using ScalarDiffCoeff.pullbackDifferential_scalarIsogeny 1 h_sub₁'
  have hcomp_diff :
      ((variableChangeIsogeny C hC).comp π_σ).pullbackDifferential
          (Affine.invariantDifferential L'_sc.weierstrassCurve.toAffine) =
        (C.u : ℂ) • Affine.invariantDifferential L₁'_sc.weierstrassCurve.toAffine := by
    have h1_inv : (1 : VariableChange ℂ)⁻¹ • L₁'_sc.weierstrassCurve.toAffine =
        (L₁.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine := by
      rw [inv_one, one_smul]; exact hW₁.symm
    have h := pullbackDifferential_variableChangeIsogeny_comp_eq_smul
      (π.map (σ : ℂ →+* ℂ)) hπ_map_diff h1_inv hC
    have hι_eq : variableChangeIsogeny (1 : VariableChange ℂ)⁻¹ h1_inv = ι₀ := by
      dsimp only [ι₀]
      exact (variableChangeIsogeny_inj (1 : VariableChange ℂ)⁻¹ 1 h1_inv _).mpr inv_one
    rw [hι_eq] at h
    simpa [π_σ, VariableChange.one_def] using h
  rw [hC_comp] at hcomp_diff
  obtain ⟨_, -, huniq_diff⟩ :=
    π'.existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hCu_eq_one : (C.u : ℂ) = 1 :=
    (huniq_diff (C.u : ℂ) hcomp_diff).trans (huniq_diff 1 hπ'_diff).symm
  have hC_one : C = 1 :=
    variableChange_eq_one_of_short_u_eq_one
      (by simp [PeriodPair.weierstrassCurve_a₁])
      (by simp [PeriodPair.weierstrassCurve_a₂])
      (by simp [PeriodPair.weierstrassCurve_a₃])
      (PeriodPair.weierstrassCurve_a₁ L'_sc)
      (PeriodPair.weierstrassCurve_a₂ L'_sc)
      (PeriodPair.weierstrassCurve_a₃ L'_sc)
      C hC hCu_eq_one
  have hW_G : L.weierstrassCurve.map (σ : ℂ →+* ℂ) = L'_sc.weierstrassCurve := by
    have : (1 : VariableChange ℂ) • (L.weierstrassCurve.map (σ : ℂ →+* ℂ)).toAffine =
        L'_sc.weierstrassCurve.toAffine := hC_one ▸ hC
    rwa [one_smul] at this
  -- Conclude `g₂`, `g₃`, and torsion `(℘, ℘')` relations for `(G, G')` with constant `c₁`.
  refine ⟨c₁, hc₁, ?_, ?_, ?_⟩
  · have ha4 := congrArg WeierstrassCurve.a₄ hW_G
    simp only [WeierstrassCurve.map_a₄, PeriodPair.weierstrassCurve_a₄, map_neg, map_div₀,
      map_ofNat, RingHom.coe_coe, L'_sc, PeriodPair.g₂_smul, hu_c_val] at ha4
    have h1 : σ L.g₂ = L'.g₂ / c₁⁻¹ ^ 4 := by linear_combination -4 * ha4
    rw [h1]; field_simp [hc₁]
  · have ha6 := congrArg WeierstrassCurve.a₆ hW_G
    simp only [WeierstrassCurve.map_a₆, PeriodPair.weierstrassCurve_a₆, map_neg, map_div₀,
      map_ofNat, RingHom.coe_coe, L'_sc, PeriodPair.g₃_smul, hu_c_val] at ha6
    have h1 : σ L.g₃ = L'.g₃ / c₁⁻¹ ^ 6 := by linear_combination -4 * ha6
    rw [h1]; field_simp [hc₁]
  · intro v_vec r_vec r'_vec hr hr' hnot
    set v₁ : Fin 2 → ℚ := ((q₁⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ).mulVec r_vec
    obtain ⟨r₁', hr₁'_rep⟩ := exists_isLatticeRep G₁' v₁
    have hnot₁ : hodgeVec P.J r_vec ∉ L₁.lattice := fun hmem ↦ hnot (hL₁_le_L hmem)
    have hQ_eq := hpt_G₁ v₁ r_vec r₁' (hrep_G₁_self r_vec) hr₁'_rep hnot₁
    -- Apply `(variableChangeIsogeny C hC).comp π_σ = π'` on points at `L₁'_sc.weierstrassPoint ...`.
    have hpt_comp := congrArg
      (fun ψ : Isogeny L₁'_sc.weierstrassCurve.toAffine L'_sc.weierstrassCurve.toAffine =>
        (Hom.ofIsogeny ψ).pointMap (L₁'_sc.weierstrassPoint ((u_c : ℂ) * hodgeVec P.J r₁')))
      hC_comp
    conv_lhs at hpt_comp => rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, ← hQ_eq, hπ_σ_pointMap]
    have hvc_one : variableChangeIsogeny C hC =
        variableChangeIsogeny (1 : VariableChange ℂ) (by rw [one_smul]; exact hW_G) := by
      subst hC_one; rfl
    rw [hvc_one, pointMap_variableChangeIsogeny_one_of_eq hW_G] at hpt_comp
    dsimp only [π, π'] at hpt_comp
    rw [AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint,
      AnalyticCM.pointMap_scalarIsogeny_weierstrassPoint, Units.val_one, one_mul, one_mul] at hpt_comp
    -- Replace `r₁'` by `r'_vec` in `L'_sc.weierstrassPoint`, as their difference lies in `L'.lattice`.
    have hdiff_L' := hrep_compat_L' v_vec r_vec r'_vec r₁' hr hr' hr₁'_rep
    have hpt_r'_eq :
        L'_sc.weierstrassPoint ((u_c : ℂ) * hodgeVec P.J r₁') =
          L'_sc.weierstrassPoint ((u_c : ℂ) * hodgeVec P.J r'_vec) := by
      rw [L'_sc.weierstrassPoint_eq_weierstrassPoint_iff, ← mul_sub,
        cm_mul_mem_lattice_smul_iff]
      exact hdiff_L'
    rw [hpt_r'_eq] at hpt_comp
    rw [L.weierstrassPoint_of_notMem hnot, Affine.Point.mapAlong_some,
      AddEquiv.cast_apply, Affine.Point.cast_some hW_G] at hpt_comp
    have hnot_r' : (u_c : ℂ) * hodgeVec P.J r'_vec ∉ L'_sc.lattice := by
      intro hmem
      rw [L'_sc.weierstrassPoint_of_mem hmem] at hpt_comp
      nomatch hpt_comp
    rw [L'_sc.weierstrassPoint_of_notMem hnot_r'] at hpt_comp
    injection hpt_comp with hx_eq hy_eq
    refine ⟨?_, ?_⟩
    · rw [RingHom.coe_coe] at hx_eq
      rw [hx_eq, PeriodPair.weierstrassP_smul, hu_c_val]
      field_simp [hc₁]
    · rw [RingHom.coe_coe, map_div₀, map_ofNat] at hy_eq
      have hy_eq' : σ (L.derivWeierstrassP (hodgeVec P.J r_vec)) =
          L'_sc.derivWeierstrassP ((u_c : ℂ) * hodgeVec P.J r'_vec) := by
        linear_combination 2 * hy_eq
      rw [hy_eq', PeriodPair.derivWeierstrassP_smul, hu_c_val]
      field_simp [hc₁]

end VasiuICM.CanonicalShimuraModel

#print axioms VasiuICM.CanonicalShimuraModel.cmMainTheorem
