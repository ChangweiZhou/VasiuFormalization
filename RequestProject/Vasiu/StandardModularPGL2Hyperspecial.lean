import RequestProject.Vasiu.StandardModularPGL2GeometricReductivity
import RequestProject.Vasiu.StandardModularAdjointLevels

namespace VasiuICM
namespace StandardModularPGL2Hyperspecial

open scoped TensorProduct
open GeneralLinearCoordinate

variable (p : ℕ) [Fact p.Prime]

local notation "O" => IntLocalizedAt p (Fact.out)
local notation "Zp" => ℤ_[p]
local notation "Qp" => ℚ_[p]
local notation "GL3O" => GeneralLinearCoordinate.affineGroup (Fin 3) O
local notation "GL3Q" => GeneralLinearCoordinate.affineGroup (Fin 3) ℚ

noncomputable local instance gl3OHopf :
    HopfAlgebra O (GeneralLinearCoordinate.Coordinate (Fin 3) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

noncomputable local instance gl3QHopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

noncomputable local instance intLocalizedAtPadicIntAlgebra : Algebra O Zp :=
  RingHom.toAlgebra (intLocalizedAtToPadicInt p)

noncomputable local instance intLocalizedAtPadicAlgebra : Algebra O Qp :=
  RingHom.toAlgebra (intLocalizedAtToPadic p)

local instance intLocalizedAtPadicIntPadicTower :
    IsScalarTower O Zp Qp :=
  IsScalarTower.of_algebraMap_eq'
    (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm

local instance intLocalizedAtRatPadicTower : IsScalarTower O ℚ Qp :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable def gl3GenericFibreComparison :
    AffineGroupHopf.Hom ((GL3O).baseChange ℚ) GL3Q :=
  (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ).symm.toBialgHom

noncomputable def gl3PadicPointsMap : (GL3O).Points Zp →* (GL3Q).Points Qp :=
  (AffineGroupHopf.Hom.pointsMap (A := Qp)
      (gl3GenericFibreComparison p)).comp
    ((AffineGroupHopf.pointsBaseChangeEquiv GL3O ℚ Qp).symm.toMonoidHom.comp
      (AffineGroupHopf.Points.mapAlg GL3O
        (IsScalarTower.toAlgHom O Zp Qp)))

theorem gl3PadicPointsMap_entry (x : (GL3O).Points Zp) (i j : Fin 3) :
    gl3PadicPointsMap p x (entry (Fin 3) ℚ i j) =
      algebraMap Zp Qp (x (entry (Fin 3) O i j)) := by
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv GL3O ℚ Qp).symm
      (AffineGroupHopf.Points.mapAlg GL3O
        (IsScalarTower.toAlgHom O Zp Qp) x))
      ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ).symm (entry (Fin 3) ℚ i j)) = _
  have hentry :
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ).symm (entry (Fin 3) ℚ i j) =
        (1 : ℚ) ⊗ₜ[O] entry (Fin 3) O i j := by
    apply (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 3) O ℚ).injective
    change
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ)
            ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
              (Fin 3) O ℚ).symm (entry (Fin 3) ℚ i j)) =
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] entry (Fin 3) O i j)
    rw [BialgEquiv.apply_symm_apply,
      GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
    rw [map_one, GeneralLinearCoordinate.coordinateMap_entry, one_mul]
  rw [hentry, AffineGroupHopf.pointsBaseChangeEquiv_symm_apply]
  rw [AffineGroupHopf.Points.mapAlg_apply, map_one, one_mul]
  rfl

theorem gl3PadicPointsMap_mem_pointIntegralSubgroup
    (x : (GL3O).Points Zp) :
    gl3PadicPointsMap p x ∈
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 3) (algebraMap Zp Qp) := by
  rw [GeneralLinearIntegralCompactness.mem_pointIntegralSubgroup_iff]
  constructor
  · intro i j
    rw [gl3PadicPointsMap_entry]
    exact ⟨x (entry (Fin 3) O i j), rfl⟩
  · intro i j
    rw [← AffineGroupHopf.Points.inv_apply, ← map_inv]
    rw [gl3PadicPointsMap_entry]
    exact ⟨(x⁻¹) (entry (Fin 3) O i j), rfl⟩

theorem pointIntegralSubgroup_mem_gl3PadicPointsMap_range
    (g : (GL3Q).Points Qp)
    (hg : g ∈ GeneralLinearIntegralCompactness.pointIntegralSubgroup
      (n := Fin 3) (algebraMap Zp Qp)) :
    g ∈ (gl3PadicPointsMap p).range := by
  change GeneralLinearIntegralCompactness.matrixIntegral (algebraMap Zp Qp)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ g) at hg
  choose A hA using hg.1
  choose B hB using hg.2
  let AM : Matrix (Fin 3) (Fin 3) Zp := fun i j => A i j
  let BM : Matrix (Fin 3) (Fin 3) Zp := fun i j => B i j
  let gM : Matrix.GeneralLinearGroup (Fin 3) Qp :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ g
  have hmapA : Matrix.map AM (algebraMap Zp Qp) =
      (gM : Matrix (Fin 3) (Fin 3) Qp) := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have hmapB : Matrix.map BM (algebraMap Zp Qp) =
      ((gM⁻¹ : Matrix.GeneralLinearGroup (Fin 3) Qp) :
        Matrix (Fin 3) (Fin 3) Qp) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hinj : Function.Injective (algebraMap Zp Qp) := by
    intro x y h
    apply PadicInt.ext
    exact h
  have hAB : AM * BM = 1 := by
    apply Matrix.map_injective hinj
    calc
      Matrix.map (AM * BM) (algebraMap Zp Qp) =
          Matrix.map AM (algebraMap Zp Qp) *
            Matrix.map BM (algebraMap Zp Qp) := Matrix.map_mul
      _ = (gM : Matrix (Fin 3) (Fin 3) Qp) *
          ((gM⁻¹ : Matrix.GeneralLinearGroup (Fin 3) Qp) :
            Matrix (Fin 3) (Fin 3) Qp) := by rw [hmapA, hmapB]
      _ = 1 := gM.val_inv
      _ = Matrix.map 1 (algebraMap Zp Qp) := by
        ext i j
        simp [Matrix.one_apply]
  have hBA : BM * AM = 1 := by
    apply Matrix.map_injective hinj
    calc
      Matrix.map (BM * AM) (algebraMap Zp Qp) =
          Matrix.map BM (algebraMap Zp Qp) *
            Matrix.map AM (algebraMap Zp Qp) := Matrix.map_mul
      _ = ((gM⁻¹ : Matrix.GeneralLinearGroup (Fin 3) Qp) :
            Matrix (Fin 3) (Fin 3) Qp) *
          (gM : Matrix (Fin 3) (Fin 3) Qp) := by rw [hmapA, hmapB]
      _ = 1 := gM.inv_val
      _ = Matrix.map 1 (algebraMap Zp Qp) := by
        ext i j
        simp [Matrix.one_apply]
  let uZ : Matrix.GeneralLinearGroup (Fin 3) Zp :=
    { val := AM, inv := BM, val_inv := hAB, inv_val := hBA }
  let xZ : (GL3O).Points Zp :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) O).symm uZ
  refine ⟨xZ, ?_⟩
  apply AffineGroupHopf.Points.toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 3) ℚ
  intro i j
  change gl3PadicPointsMap p xZ (entry (Fin 3) ℚ i j) =
    g (entry (Fin 3) ℚ i j)
  rw [gl3PadicPointsMap_entry]
  have hxentry : xZ (entry (Fin 3) O i j) = AM i j := by
    change
      (((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) O xZ :
          Matrix.GeneralLinearGroup (Fin 3) Zp) :
        Matrix (Fin 3) (Fin 3) Zp) i j) = AM i j
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) O xZ =
        uZ by exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 3) O).apply_symm_apply _]
  rw [hxentry]
  calc
    algebraMap Zp Qp (AM i j) =
        ((gM : Matrix (Fin 3) (Fin 3) Qp) i j) :=
      congr_fun (congr_fun hmapA i) j
    _ = g (entry (Fin 3) ℚ i j) := rfl

theorem gl3PadicPointsMap_rationalized
    (x : (GL3O).Points Zp)
    (a : GeneralLinearCoordinate.Coordinate (Fin 3) O) :
    gl3PadicPointsMap p x
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)) =
      algebraMap Zp Qp (x a) := by
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv GL3O ℚ Qp).symm
      (AffineGroupHopf.Points.mapAlg GL3O
        (IsScalarTower.toAlgHom O Zp Qp) x))
      ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ).symm
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a))) = _
  rw [BialgEquiv.symm_apply_apply]
  rw [AffineGroupHopf.pointsBaseChangeEquiv_symm_apply]
  rw [AffineGroupHopf.Points.mapAlg_apply, map_one, one_mul]
  rfl

theorem rationalized_integralKernel_mem_adjointKernel
    (a : GeneralLinearCoordinate.Coordinate (Fin 3) O)
    (ha : a ∈ (GL2AdjointIntegralModel.integralAdjointKernel
      p (Fact.out)).toIdeal) :
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a) ∈
        GL2Adjoint.adjointKernel.toIdeal := by
  change GL2Adjoint.adjointBialgHom
    ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)) = 0
  rw [← GL2AdjointIntegralModel.adjointBialgHom_baseChange_natural
    p (Fact.out)]
  rw [AffineGroupHopf.Hom.baseChange_tmul]
  have ha0 : GL2AdjointBase.adjointBialgHom O a = 0 :=
    (GL2AdjointIntegralModel.mem_integralAdjointKernel p (Fact.out) a).mp ha
  have ha0' : GL2AdjointBase.adjointHom O a = 0 := ha0
  rw [ha0']
  simp

theorem ambient_integral_point_annihilates_integralAdjointKernel
    (g : GL2Adjoint.pgl2.Points Qp)
    (xZ : (GL3O).Points Zp)
    (hx : gl3PadicPointsMap p xZ =
      AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion g) :
    ∀ a ∈ (GL2AdjointIntegralModel.integralAdjointKernel
      p (Fact.out)).toIdeal, xZ a = 0 := by
  intro a ha
  apply PadicInt.ext
  have hyMem :
      AffineGroupHopf.Hom.pointsMap (A := Qp)
          GL2Adjoint.adjointImageInclusion g ∈
        (GL2AdjointIntegralModel.rationalAdjointClosedSubgroup.points Qp) :=
    ⟨g, rfl⟩
  have hyZero :=
    (AffineGroupHopf.ClosedSubgroup.mem_points_iff
      GL2AdjointIntegralModel.rationalAdjointClosedSubgroup
      (AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion g)).mp hyMem
      ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a))
      (rationalized_integralKernel_mem_adjointKernel p a ha)
  calc
    algebraMap Zp Qp (xZ a) =
        gl3PadicPointsMap p xZ
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)) :=
      (gl3PadicPointsMap_rationalized p xZ a).symm
    _ = AffineGroupHopf.Hom.pointsMap (A := Qp)
          GL2Adjoint.adjointImageInclusion g
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)) := by rw [hx]
    _ = 0 := hyZero
    _ = algebraMap Zp Qp (0 : Zp) := (map_zero _).symm

theorem ambient_integral_point_factors
    (g : GL2Adjoint.pgl2.Points Qp)
    (xZ : (GL3O).Points Zp)
    (hx : gl3PadicPointsMap p xZ =
      AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion g) :
    ∃ z : (GL2AdjointIntegralModel.integralPGL2
        p (Fact.out)).Points Zp,
      AffineGroupHopf.Hom.pointsMap (A := Zp)
        (GL2AdjointIntegralModel.integralAdjointClosedSubgroup
          p (Fact.out)).inclusion z = xZ := by
  exact (AffineGroupHopf.ClosedSubgroup.mem_points_iff
    (GL2AdjointIntegralModel.integralAdjointClosedSubgroup p (Fact.out))
    xZ).mpr
      (ambient_integral_point_annihilates_integralAdjointKernel p g xZ hx)

theorem integralPGL2GenericFibreEquiv_symm_rationalized_mk
    (a : GeneralLinearCoordinate.Coordinate (Fin 3) O) :
    (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv
      p (Fact.out)).symm
        (GL2Adjoint.adjointKernel.mkAlgHom
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a))) =
      (1 : ℚ) ⊗ₜ[O]
        (GL2AdjointIntegralModel.integralAdjointKernel
          p (Fact.out)).mkAlgHom a := by
  apply (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv
    p (Fact.out)).injective
  change
    (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p (Fact.out))
        ((GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv
          p (Fact.out)).symm
          (GL2Adjoint.adjointKernel.mkAlgHom
            ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
              (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)))) =
      (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p (Fact.out))
        ((1 : ℚ) ⊗ₜ[O]
          (GL2AdjointIntegralModel.integralAdjointKernel
            p (Fact.out)).mkAlgHom a)
  rw [BialgEquiv.apply_symm_apply]
  exact (GL2AdjointIntegralModel.integralPGL2GenericFibreNativeEquiv_one_tmul_mk
    p (Fact.out) a).symm

theorem integralPGL2_padic_ambient_compatibility
    (z : (GL2AdjointIntegralModel.integralPGL2
      p (Fact.out)).Points Zp) :
    AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion
        ((FixedStandardIntegralModelAtP.representedPGL2
          p (Fact.out)).padicIntegralPointsMap p z) =
      gl3PadicPointsMap p
        (AffineGroupHopf.Hom.pointsMap (A := Zp)
          (GL2AdjointIntegralModel.integralAdjointClosedSubgroup
            p (Fact.out)).inclusion z) := by
  apply AffineGroupHopf.Points.toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 3) ℚ
  intro i j
  let a := entry (Fin 3) O i j
  let q := (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)
  have hq : q = entry (Fin 3) ℚ i j := by
    dsimp [q, a]
    rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
    rw [map_one, GeneralLinearCoordinate.coordinateMap_entry, one_mul]
  change
    AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion
        ((FixedStandardIntegralModelAtP.representedPGL2
          p (Fact.out)).padicIntegralPointsMap p z)
        (entry (Fin 3) ℚ i j) =
      gl3PadicPointsMap p
        (AffineGroupHopf.Hom.pointsMap (A := Zp)
          (GL2AdjointIntegralModel.integralAdjointClosedSubgroup
            p (Fact.out)).inclusion z)
        (entry (Fin 3) ℚ i j)
  rw [← hq]
  rw [gl3PadicPointsMap_rationalized]
  change
    ((FixedStandardIntegralModelAtP.representedPGL2
      p (Fact.out)).padicIntegralPointsMap p z)
        (GL2Adjoint.adjointKernel.mkAlgHom q) =
      algebraMap Zp Qp
        (z ((GL2AdjointIntegralModel.integralAdjointKernel
          p (Fact.out)).mkAlgHom a))
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv
        (GL2AdjointIntegralModel.integralPGL2 p (Fact.out)) ℚ Qp).symm
      (AffineGroupHopf.Points.mapAlg
        (GL2AdjointIntegralModel.integralPGL2 p (Fact.out))
        (IsScalarTower.toAlgHom O Zp Qp) z))
      ((GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv
        p (Fact.out)).symm (GL2Adjoint.adjointKernel.mkAlgHom q)) = _
  rw [show (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv
      p (Fact.out)).symm (GL2Adjoint.adjointKernel.mkAlgHom q) =
        (1 : ℚ) ⊗ₜ[O]
          (GL2AdjointIntegralModel.integralAdjointKernel
            p (Fact.out)).mkAlgHom a by
      exact integralPGL2GenericFibreEquiv_symm_rationalized_mk p a]
  rw [AffineGroupHopf.pointsBaseChangeEquiv_symm_apply]
  rw [AffineGroupHopf.Points.mapAlg_apply, map_one, one_mul]
  rfl

theorem representedPGL2_padicIntegralLevel_eq_adjointIntegralSubgroup :
    (FixedStandardIntegralModelAtP.representedPGL2
        p (Fact.out)).padicIntegralLevel p =
      GL2AdjointIntegralLevel.adjointIntegralSubgroup
        (StandardModularAdjointCompactness.PAdic.integralRingHom p) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    change AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion
        ((FixedStandardIntegralModelAtP.representedPGL2
          p (Fact.out)).padicIntegralPointsMap p z) ∈
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 3)
        (StandardModularAdjointCompactness.PAdic.integralRingHom p)
    rw [integralPGL2_padic_ambient_compatibility]
    exact gl3PadicPointsMap_mem_pointIntegralSubgroup p _
  · intro hg
    change AffineGroupHopf.Hom.pointsMap (A := Qp)
        GL2Adjoint.adjointImageInclusion g ∈
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 3)
        (StandardModularAdjointCompactness.PAdic.integralRingHom p) at hg
    obtain ⟨xZ, hx⟩ :=
      pointIntegralSubgroup_mem_gl3PadicPointsMap_range p _ hg
    obtain ⟨z, hz⟩ := ambient_integral_point_factors p g xZ hx
    refine ⟨z, ?_⟩
    apply GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion.pointsMap_injective
    calc
      AffineGroupHopf.Hom.pointsMap (A := Qp)
          GL2Adjoint.adjointImageInclusion
          ((FixedStandardIntegralModelAtP.representedPGL2
            p (Fact.out)).padicIntegralPointsMap p z) =
        gl3PadicPointsMap p
          (AffineGroupHopf.Hom.pointsMap (A := Zp)
            (GL2AdjointIntegralModel.integralAdjointClosedSubgroup
              p (Fact.out)).inclusion z) :=
        integralPGL2_padic_ambient_compatibility p z
      _ = gl3PadicPointsMap p xZ := by rw [hz]
      _ = AffineGroupHopf.Hom.pointsMap (A := Qp)
          GL2Adjoint.adjointImageInclusion g := hx

theorem standardModularAdjointPAdicLevel_is_exact_integral_points :
    (standardModularAdjointPAdicLevel p (Fact.out)).subgroup =
      (FixedStandardIntegralModelAtP.representedPGL2
        p (Fact.out)).padicIntegralLevel p := by
  rw [representedPGL2_padicIntegralLevel_eq_adjointIntegralSubgroup]
  rfl

end StandardModularPGL2Hyperspecial
end VasiuICM
