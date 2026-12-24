import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MvPolynomial
import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility
import RequestProject.Concrete.GeneralLinearHopf
import Mathlib.NumberTheory.Padics.ProperSpace

namespace VasiuICM

open GeneralLinearCoordinate

noncomputable local instance compactnessIntegralGL2Hopf
    (p : ℕ) [Fact p.Prime] :
    HopfAlgebra (IntLocalizedAt p (Fact.out))
      (GeneralLinearCoordinate.Coordinate
        (Fin 2) (IntLocalizedAt p (Fact.out))) :=
  GeneralLinearCoordinate.hopfAlgebra
    (Fin 2) (IntLocalizedAt p (Fact.out))

noncomputable local instance compactnessRationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable def rationalPadicIntegralSet (p : ℕ) [Fact p.Prime] :
    Set ℚ_[p] := {x | ‖x‖ ≤ 1}

theorem rationalPadicIntegralSet_isCompact (p : ℕ) [Fact p.Prime] :
    IsCompact (rationalPadicIntegralSet p) := by
  simpa [rationalPadicIntegralSet, Metric.closedBall, dist_eq_norm] using!
    (isCompact_closedBall (0 : ℚ_[p]) 1)

theorem rationalPadicIntegralSet_isOpen (p : ℕ) [Fact p.Prime] :
    IsOpen (rationalPadicIntegralSet p) := by
  simpa [rationalPadicIntegralSet, Metric.closedBall, dist_eq_norm] using!
    (IsUltrametricDist.isOpen_closedBall (x := (0 : ℚ_[p])) one_ne_zero)

section

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance intLocalizedAtPadicIntAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℤ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadicInt p)

noncomputable local instance intLocalizedAtPadicAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℚ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadic p)

local instance intLocalizedAtPadicIntPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq'
    (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm

local instance intLocalizedAtRatPadicTowerProbe :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℚ ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem padicIntegralPointsMap_entry
    (x : (FixedStandardIntegralModelAtP.generalLinearTwo
      p (Fact.out)).model.Points ℤ_[p])
    (i j : Fin 2) :
    FixedStandardIntegralModelAtP.padicIntegralPointsMap p
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)) x
        (entry (Fin 2) ℚ i j) =
      algebraMap ℤ_[p] ℚ_[p]
        (x (entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j)) := by
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).model
        ℚ ℚ_[p]).symm
      (AffineGroupHopf.Points.mapAlg
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).model
        (IsScalarTower.toAlgHom
          (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))
      ((FixedStandardIntegralModelAtP.generalLinearTwo
        p (Fact.out)).genericFibreComparison
          (entry (Fin 2) ℚ i j)) = _
  change
    ((AffineGroupHopf.pointsBaseChangeEquiv
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).model
        ℚ ℚ_[p]).symm
      (AffineGroupHopf.Points.mapAlg
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)).model
        (IsScalarTower.toAlgHom
          (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))
      ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ).symm
          (entry (Fin 2) ℚ i j)) = _
  have hentry :
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ).symm
          (entry (Fin 2) ℚ i j) =
        (1 : ℚ) ⊗ₜ[IntLocalizedAt p (Fact.out)]
          entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j := by
    apply (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ).injective
    change
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ)
            ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
              (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ).symm
                (entry (Fin 2) ℚ i j)) =
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p (Fact.out)) ℚ)
            ((1 : ℚ) ⊗ₜ[IntLocalizedAt p (Fact.out)]
              entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j)
    rw [BialgEquiv.apply_symm_apply,
      GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
    rw [map_one, GeneralLinearCoordinate.coordinateMap_entry, one_mul]
  rw [hentry, AffineGroupHopf.pointsBaseChangeEquiv_symm_apply]
  rw [AffineGroupHopf.Points.mapAlg_apply, map_one, one_mul]
  rfl

end

namespace GeneralLinearTwoPAdicCompactness

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance intLocalizedAtPadicIntAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℤ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadicInt p)

noncomputable local instance intLocalizedAtPadicAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℚ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadic p)

local instance intLocalizedAtPadicIntPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq'
    (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm

local instance intLocalizedAtRatPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℚ ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq' rfl

abbrev MatrixGroup := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

noncomputable abbrev pointTopology :
    TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points ℚ_[p]) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveShimura.rationalGroup ℚ_[p]

theorem mem_integralSet_iff_range (x : ℚ_[p]) :
    x ∈ rationalPadicIntegralSet p ↔
      ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = x := by
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact z.2

theorem integralSet_zero : (0 : ℚ_[p]) ∈ rationalPadicIntegralSet p := by
  exact norm_zero.le.trans zero_le_one

theorem integralSet_one : (1 : ℚ_[p]) ∈ rationalPadicIntegralSet p := by
  simp [rationalPadicIntegralSet]

theorem integralSet_add {x y : ℚ_[p]}
    (hx : x ∈ rationalPadicIntegralSet p)
    (hy : y ∈ rationalPadicIntegralSet p) :
    x + y ∈ rationalPadicIntegralSet p := by
  obtain ⟨a, rfl⟩ := (mem_integralSet_iff_range p x).mp hx
  obtain ⟨b, rfl⟩ := (mem_integralSet_iff_range p y).mp hy
  rw [← map_add]
  exact (mem_integralSet_iff_range p _).mpr ⟨a + b, rfl⟩

theorem integralSet_mul {x y : ℚ_[p]}
    (hx : x ∈ rationalPadicIntegralSet p)
    (hy : y ∈ rationalPadicIntegralSet p) :
    x * y ∈ rationalPadicIntegralSet p := by
  obtain ⟨a, rfl⟩ := (mem_integralSet_iff_range p x).mp hx
  obtain ⟨b, rfl⟩ := (mem_integralSet_iff_range p y).mp hy
  rw [← map_mul]
  exact (mem_integralSet_iff_range p _).mpr ⟨a * b, rfl⟩

theorem integralSet_ite (i j : Fin 2) :
    (if i = j then (1 : ℚ_[p]) else 0) ∈ rationalPadicIntegralSet p := by
  by_cases h : i = j
  · simp [h, integralSet_one]
  · simp [h, integralSet_zero]

theorem integralSet_sum_fin_two {f : Fin 2 → ℚ_[p]}
    (hf : ∀ i, f i ∈ rationalPadicIntegralSet p) :
    (∑ i, f i) ∈ rationalPadicIntegralSet p := by
  rw [Fin.sum_univ_two]
  exact integralSet_add p (hf 0) (hf 1)

def matrixIntegral (g : MatrixGroup p) : Prop :=
  (∀ i j : Fin 2,
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j ∈ rationalPadicIntegralSet p) ∧
  (∀ i j : Fin 2,
    (((g⁻¹ : MatrixGroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) ∈
      rationalPadicIntegralSet p)

theorem matrixIntegral_one : matrixIntegral p (1 : MatrixGroup p) := by
  constructor <;> intro i j
  · exact integralSet_ite p i j
  · exact integralSet_ite p i j

theorem matrixIntegral_mul {g h : MatrixGroup p}
    (hg : matrixIntegral p g) (hh : matrixIntegral p h) :
    matrixIntegral p (g * h) := by
  constructor
  · intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply integralSet_sum_fin_two p
    intro r
    exact integralSet_mul p (hg.1 i r) (hh.1 r j)
  · intro i j
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    apply integralSet_sum_fin_two p
    intro r
    exact integralSet_mul p (hh.2 i r) (hg.2 r j)

theorem matrixIntegral_inv {g : MatrixGroup p}
    (hg : matrixIntegral p g) : matrixIntegral p g⁻¹ := by
  constructor
  · exact hg.2
  · simpa [matrixIntegral] using! hg.1

noncomputable def matrixIntegralSubgroup : Subgroup (MatrixGroup p) where
  carrier := {g | matrixIntegral p g}
  one_mem' := matrixIntegral_one p
  mul_mem' := fun hg hh => matrixIntegral_mul p hg hh
  inv_mem' := fun hg => matrixIntegral_inv p hg

noncomputable def integralLevel :
    Subgroup (ModularCurveShimura.rationalGroup.Points ℚ_[p]) :=
  Subgroup.comap
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).toMonoidHom
    (matrixIntegralSubgroup p)

theorem point_entry
    (g : ModularCurveShimura.rationalGroup.Points ℚ_[p])
    (i j : Fin 2) :
    (((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        MatrixGroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) =
      g (entry (Fin 2) ℚ i j) :=
  rfl

theorem point_inverse_entry
    (g : ModularCurveShimura.rationalGroup.Points ℚ_[p])
    (i j : Fin 2) :
    ((((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        MatrixGroup p)⁻¹ : MatrixGroup p) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) =
      g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
  have h := congrArg
    (fun M : MatrixGroup p =>
      ((M : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j))
    (map_inv (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ) g)
  calc
    ((((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        MatrixGroup p)⁻¹ : MatrixGroup p) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) =
        (((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
            (g⁻¹) : MatrixGroup p) :
              Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) := h.symm
    _ = (g⁻¹ : ModularCurveShimura.rationalGroup.Points ℚ_[p])
          (entry (Fin 2) ℚ i j) := rfl
    _ = g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) := by
      rw [AffineGroupHopf.Points.inv_apply]

theorem mem_integralLevel_iff
    (g : ModularCurveShimura.rationalGroup.Points ℚ_[p]) :
    g ∈ integralLevel p ↔
      (∀ i j : Fin 2,
        g (entry (Fin 2) ℚ i j) ∈ rationalPadicIntegralSet p) ∧
      (∀ i j : Fin 2,
        g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
          rationalPadicIntegralSet p) := by
  change matrixIntegral p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) ↔ _
  simp [matrixIntegral, point_entry, point_inverse_entry]

theorem integralLevel_isOpen :
    @IsOpen
      (ModularCurveShimura.rationalGroup.Points ℚ_[p])
      (pointTopology p)
      (integralLevel p :
        Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) := by
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points ℚ_[p]) := pointTopology p
  rw [show
      (integralLevel p :
        Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) =
        {g |
          (∀ i j : Fin 2,
            g (entry (Fin 2) ℚ i j) ∈ rationalPadicIntegralSet p) ∧
          (∀ i j : Fin 2,
            g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalPadicIntegralSet p)} by
        ext g
        exact mem_integralLevel_iff p g]
  rw [Set.setOf_and]
  apply IsOpen.inter
  · change IsOpen
        {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
          ∀ i j : Fin 2,
            g (entry (Fin 2) ℚ i j) ∈ rationalPadicIntegralSet p}
    rw [show
        {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
          ∀ i j : Fin 2,
            g (entry (Fin 2) ℚ i j) ∈ rationalPadicIntegralSet p} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
              g (entry (Fin 2) ℚ i j) ∈ rationalPadicIntegralSet p}) by
          ext g
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (rationalPadicIntegralSet_isOpen p).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        ModularCurveShimura.rationalGroup ℚ_[p] (entry (Fin 2) ℚ i j))
  · change IsOpen
        {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
          ∀ i j : Fin 2,
            g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalPadicIntegralSet p}
    rw [show
        {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
          ∀ i j : Fin 2,
            g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
              rationalPadicIntegralSet p} =
          (⋂ i : Fin 2, ⋂ j : Fin 2,
            {g : ModularCurveShimura.rationalGroup.Points ℚ_[p] |
              g (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)) ∈
                rationalPadicIntegralSet p}) by
          ext g
          simp]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (rationalPadicIntegralSet_isOpen p).preimage
      (AffineGroupHopf.Points.evaluation_continuous
        ModularCurveShimura.rationalGroup ℚ_[p]
          (HopfAlgebra.antipode ℚ (entry (Fin 2) ℚ i j)))

theorem padicIntegralPointsMap_mem_integralLevel
    (x : (FixedStandardIntegralModelAtP.generalLinearTwo
      p (Fact.out)).model.Points ℤ_[p]) :
    FixedStandardIntegralModelAtP.padicIntegralPointsMap p
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)) x ∈
      integralLevel p := by
  rw [mem_integralLevel_iff]
  constructor
  · intro i j
    rw [padicIntegralPointsMap_entry]
    exact (mem_integralSet_iff_range p _).mpr
      ⟨x (entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j), rfl⟩
  · intro i j
    rw [← AffineGroupHopf.Points.inv_apply]
    rw [← map_inv]
    rw [padicIntegralPointsMap_entry]
    exact (mem_integralSet_iff_range p _).mpr
      ⟨(x⁻¹) (entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j), rfl⟩

noncomputable def integralRingHom : ℤ_[p] →+* ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p]

theorem integralRingHom_injective : Function.Injective (integralRingHom p) := by
  intro x y h
  apply PadicInt.ext
  exact h

abbrev IntegralMatrix := Matrix (Fin 2) (Fin 2) ℤ_[p]

theorem integralLevel_mem_padicIntegralLevel
    (g : ModularCurveShimura.rationalGroup.Points ℚ_[p])
    (hg : g ∈ integralLevel p) :
    g ∈ (FixedStandardIntegralModelAtP.generalLinearTwo
      p (Fact.out)).padicIntegralLevel p := by
  change matrixIntegral p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) at hg
  choose A hA using fun i j =>
    (mem_integralSet_iff_range p _).mp (hg.1 i j)
  choose B hB using fun i j =>
    (mem_integralSet_iff_range p _).mp (hg.2 i j)
  let AM : IntegralMatrix p := fun i j => A i j
  let BM : IntegralMatrix p := fun i j => B i j
  let gM : MatrixGroup p :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g
  have hmapA : Matrix.map AM (integralRingHom p) =
      (gM : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have hmapB : Matrix.map BM (integralRingHom p) =
      ((gM⁻¹ : MatrixGroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hAB : AM * BM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective p)
    calc
      Matrix.map (AM * BM) (integralRingHom p) =
          Matrix.map AM (integralRingHom p) *
            Matrix.map BM (integralRingHom p) := Matrix.map_mul
      _ = (gM : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
          ((gM⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) := by rw [hmapA, hmapB]
      _ = 1 := gM.val_inv
      _ = Matrix.map 1 (integralRingHom p) := by
        ext i j
        simp [Matrix.one_apply]
  have hBA : BM * AM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective p)
    calc
      Matrix.map (BM * AM) (integralRingHom p) =
          Matrix.map BM (integralRingHom p) *
            Matrix.map AM (integralRingHom p) := Matrix.map_mul
      _ = ((gM⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) *
          (gM : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by rw [hmapA, hmapB]
      _ = 1 := gM.inv_val
      _ = Matrix.map 1 (integralRingHom p) := by
        ext i j
        simp [Matrix.one_apply]
  let uZ : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] :=
    { val := AM
      inv := BM
      val_inv := hAB
      inv_val := hBA }
  let xZ : (FixedStandardIntegralModelAtP.generalLinearTwo
      p (Fact.out)).model.Points ℤ_[p] :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) (IntLocalizedAt p (Fact.out))).symm uZ
  refine ⟨xZ, ?_⟩
  apply AffineGroupHopf.Points.toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℚ
  intro i j
  change
    FixedStandardIntegralModelAtP.padicIntegralPointsMap p
        (FixedStandardIntegralModelAtP.generalLinearTwo p (Fact.out)) xZ
        (entry (Fin 2) ℚ i j) =
      g (entry (Fin 2) ℚ i j)
  rw [padicIntegralPointsMap_entry]
  have hxentry :
      xZ (entry (Fin 2) (IntLocalizedAt p (Fact.out)) i j) = AM i j := by
    change
      (((GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) (IntLocalizedAt p (Fact.out))) xZ :
            Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) :
          Matrix (Fin 2) (Fin 2) ℤ_[p]) i j = AM i j
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) (IntLocalizedAt p (Fact.out)) xZ = uZ by
      exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) (IntLocalizedAt p (Fact.out))).apply_symm_apply _]
  rw [hxentry]
  change integralRingHom p (AM i j) = g (entry (Fin 2) ℚ i j)
  calc
    integralRingHom p (AM i j) =
        ((gM : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) := by
      exact congr_fun (congr_fun hmapA i) j
    _ = g (entry (Fin 2) ℚ i j) := rfl

theorem fixedCoverPAdicLevel_subgroup_eq_integralLevel :
    (fixedCoverPAdicLevel p (Fact.out)).subgroup = integralLevel p := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact padicIntegralPointsMap_mem_integralLevel p x
  · exact integralLevel_mem_padicIntegralLevel p g

noncomputable local instance integralMatrixCompactSpace :
    CompactSpace (IntegralMatrix p) := by
  change CompactSpace (Fin 2 → Fin 2 → ℤ_[p])
  infer_instance

def inversePairSet : Set (IntegralMatrix p × IntegralMatrix p) :=
  {z | z.1 * z.2 = 1 ∧ z.2 * z.1 = 1}

theorem inversePairSet_isClosed : IsClosed (inversePairSet p) := by
  rw [inversePairSet, Set.setOf_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  · exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const

noncomputable def InversePairs := inversePairSet p

noncomputable local instance inversePairsCompactSpace :
    CompactSpace (InversePairs p) := by
  exact isCompact_iff_compactSpace.mp (inversePairSet_isClosed p).isCompact

noncomputable def inversePairMatrixUnit
    (z : InversePairs p) : MatrixGroup p :=
  { val := Matrix.map z.1.1 (integralRingHom p)
    inv := Matrix.map z.1.2 (integralRingHom p)
    val_inv := by
      calc
        Matrix.map z.1.1 (integralRingHom p) *
            Matrix.map z.1.2 (integralRingHom p) =
          Matrix.map (z.1.1 * z.1.2) (integralRingHom p) :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 (integralRingHom p) := by rw [z.2.1]
        _ = 1 := by ext i j; simp [Matrix.one_apply]
    inv_val := by
      calc
        Matrix.map z.1.2 (integralRingHom p) *
            Matrix.map z.1.1 (integralRingHom p) =
          Matrix.map (z.1.2 * z.1.1) (integralRingHom p) :=
            Matrix.map_mul.symm
        _ = Matrix.map 1 (integralRingHom p) := by rw [z.2.2]
        _ = 1 := by ext i j; simp [Matrix.one_apply] }

theorem inversePairMatrixUnit_mem (z : InversePairs p) :
    matrixIntegral p (inversePairMatrixUnit p z) := by
  constructor
  · intro i j
    exact (mem_integralSet_iff_range p _).mpr ⟨z.1.1 i j, rfl⟩
  · intro i j
    exact (mem_integralSet_iff_range p _).mpr ⟨z.1.2 i j, rfl⟩

theorem inversePairMatrixUnit_surjective
    (g : MatrixGroup p) (hg : matrixIntegral p g) :
    ∃ z : InversePairs p, inversePairMatrixUnit p z = g := by
  choose A hA using fun i j =>
    (mem_integralSet_iff_range p _).mp (hg.1 i j)
  choose B hB using fun i j =>
    (mem_integralSet_iff_range p _).mp (hg.2 i j)
  let AM : IntegralMatrix p := fun i j => A i j
  let BM : IntegralMatrix p := fun i j => B i j
  have hmapA : Matrix.map AM (integralRingHom p) =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have hmapB : Matrix.map BM (integralRingHom p) =
      ((g⁻¹ : MatrixGroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    apply Matrix.ext
    intro i j
    exact hB i j
  have hAB : AM * BM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective p)
    calc
      Matrix.map (AM * BM) (integralRingHom p) =
          Matrix.map AM (integralRingHom p) *
            Matrix.map BM (integralRingHom p) := Matrix.map_mul
      _ = (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
          ((g⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) := by rw [hmapA, hmapB]
      _ = 1 := g.val_inv
      _ = Matrix.map 1 (integralRingHom p) := by
        ext i j
        simp [Matrix.one_apply]
  have hBA : BM * AM = 1 := by
    apply Matrix.map_injective (integralRingHom_injective p)
    calc
      Matrix.map (BM * AM) (integralRingHom p) =
          Matrix.map BM (integralRingHom p) *
            Matrix.map AM (integralRingHom p) := Matrix.map_mul
      _ = ((g⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) *
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by rw [hmapA, hmapB]
      _ = 1 := g.inv_val
      _ = Matrix.map 1 (integralRingHom p) := by
        ext i j
        simp [Matrix.one_apply]
  let z : InversePairs p := ⟨(AM, BM), hAB, hBA⟩
  refine ⟨z, ?_⟩
  apply Units.ext
  exact hmapA

noncomputable def inversePairPoint
    (z : InversePairs p) :
    ModularCurveShimura.rationalGroup.Points ℚ_[p] :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (inversePairMatrixUnit p z)

theorem firstMatrix_continuous :
    Continuous (fun z : InversePairs p =>
      Matrix.map z.1.1 (integralRingHom p)) := by
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst.comp continuous_subtype_val)))

theorem secondMatrix_continuous :
    Continuous (fun z : InversePairs p =>
      Matrix.map z.1.2 (integralRingHom p)) := by
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.comp
    ((continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val)))

theorem polynomialEval_continuous
    (q : GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ) :
    Continuous (fun z : InversePairs p =>
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
        (inversePairMatrixUnit p z) q) := by
  have hcoords : Continuous (fun z : InversePairs p =>
      fun ij : Fin 2 × Fin 2 =>
        (inversePairMatrixUnit p z :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) ij.1 ij.2) := by
    exact continuous_pi fun ij => (firstMatrix_continuous p).matrix_elem ij.1 ij.2
  have h := (MvPolynomial.continuous_eval
    (q.map (algebraMap ℚ ℚ_[p]))).comp hcoords
  simpa [GeneralLinearCoordinate.polynomialEval] using! h

theorem inverseDet_continuous :
    Continuous (fun z : InversePairs p =>
      Matrix.det (((inversePairMatrixUnit p z)⁻¹ : MatrixGroup p) :
        Matrix (Fin 2) (Fin 2) ℚ_[p])) := by
  convert (secondMatrix_continuous p).matrix_det using 1
  -- Mathlib v4.31: `convert` no longer closes the remaining definitional goal.
  all_goals first
    | with_unfolding_all rfl
    | (funext z; with_unfolding_all rfl)

theorem inversePairPoint_eval_eq
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
    (z : InversePairs p) :
    inversePairPoint p z x =
      GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ
          (inversePairMatrixUnit p z)
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).1 *
        Matrix.det (((inversePairMatrixUnit p z)⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) ^
          (IsLocalization.Away.sec
            (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ) x).2 := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  let g := inversePairMatrixUnit p z
  have hsec := IsLocalization.Away.sec_spec d x
  have heval := congrArg
    (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g) hsec
  have heval' :
      GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n =
        GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q := by
    simpa [d, n, q,
      GeneralLinearCoordinate.pointOfMatrix_algebraMap,
      GeneralLinearCoordinate.polynomialEval_universalDeterminant] using heval
  have hdet :
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
          Matrix.det ((g⁻¹ : MatrixGroup p) :
            Matrix (Fin 2) (Fin 2) ℚ_[p]) = 1 := by
    rw [← Matrix.det_mul]
    rw [show (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
        ((g⁻¹ : MatrixGroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = 1
      from g.val_inv]
    simp
  change GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x = _
  change _ = GeneralLinearCoordinate.polynomialEval (Fin 2) ℚ g q *
    Matrix.det ((g⁻¹ : MatrixGroup p) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n
  calc
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x =
        GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n *
            Matrix.det ((g⁻¹ : MatrixGroup p) :
              Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n) := by
                rw [← mul_pow, hdet, one_pow, mul_one]
    _ = (GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ g x *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n) *
        Matrix.det ((g⁻¹ : MatrixGroup p) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) ^ n := by rw [mul_assoc]
    _ = _ := by rw [heval']

theorem inversePairPoint_eval_continuous
    (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :
    Continuous (fun z : InversePairs p => inversePairPoint p z x) := by
  let d := GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ
  let n := (IsLocalization.Away.sec d x).2
  let q := (IsLocalization.Away.sec d x).1
  have h := (polynomialEval_continuous p q).mul
    ((inverseDet_continuous p).pow n)
  convert h using 1
  funext z
  exact inversePairPoint_eval_eq p x z

theorem inversePairPoint_continuous :
    @Continuous (InversePairs p)
      (ModularCurveShimura.rationalGroup.Points ℚ_[p])
      _ (pointTopology p) (inversePairPoint p) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun x => inversePairPoint_eval_continuous p x

theorem inversePairPoint_range :
    Set.range (inversePairPoint p) =
      (integralLevel p :
        Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    change matrixIntegral p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint p z))
    rw [show GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (inversePairPoint p z) = inversePairMatrixUnit p z by
      exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℚ).apply_symm_apply _]
    exact inversePairMatrixUnit_mem p z
  · intro hg
    change matrixIntegral p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) at hg
    obtain ⟨z, hz⟩ := inversePairMatrixUnit_surjective p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) hg
    refine ⟨z, ?_⟩
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
    calc
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (inversePairPoint p z) = inversePairMatrixUnit p z :=
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv
          (Fin 2) ℚ).apply_symm_apply _
      _ = GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g := hz

theorem integralLevel_isCompact :
    @IsCompact
      (ModularCurveShimura.rationalGroup.Points ℚ_[p])
      (pointTopology p)
      (integralLevel p :
        Set (ModularCurveShimura.rationalGroup.Points ℚ_[p])) := by
  letI : TopologicalSpace
      (ModularCurveShimura.rationalGroup.Points ℚ_[p]) := pointTopology p
  rw [← inversePairPoint_range]
  simpa only [Set.image_univ] using!
    (isCompact_univ.image (inversePairPoint_continuous p))

theorem fixedCoverPAdicLevel_isCompactOpen :
    (fixedCoverPAdicLevel p (Fact.out)).IsCompactOpen := by
  constructor
  · rw [fixedCoverPAdicLevel_subgroup_eq_integralLevel]
    exact integralLevel_isCompact p
  · rw [fixedCoverPAdicLevel_subgroup_eq_integralLevel]
    exact integralLevel_isOpen p

end GeneralLinearTwoPAdicCompactness

/-- The canonical `GL₂(ℤ_p)` level is compact open in `GL₂(ℚ_p)`. -/
theorem fixedCoverPAdicLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (fixedCoverPAdicLevel p hp).IsCompactOpen := by
  letI : Fact p.Prime := ⟨hp⟩
  exact GeneralLinearTwoPAdicCompactness.fixedCoverPAdicLevel_isCompactOpen p

end VasiuICM
