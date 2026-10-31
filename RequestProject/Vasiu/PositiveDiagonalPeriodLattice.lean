import RequestProject.Vasiu.StandardModularPeriodCoordinate
import RequestProject.Vasiu.StandardModularMarkedPeriodComparison

/-! Exact first-period cyclic lattice map for the positive diagonal.
This constructs an additive map of the ORIGINAL period-model point groups,
not a scheme morphism, and makes no algebraicity/Hecke premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodCoordinate StandardModularPeriodWeierstrass

variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

def positiveDiagonalPeriodHodge : HodgeDomain :=
  hodgePointOfPeriod ⟨(d : ℂ) * period J, by
    simpa only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero] using
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) (period_im_ne_zero J)⟩

@[simp] theorem positiveDiagonalPeriodHodge_period :
    period (positiveDiagonalPeriodHodge J d hd) = (d : ℂ) * period J :=
  period_hodgePointOfPeriod _

theorem positiveDiagonalPeriod_lattice (z : ℂ) (hz : z ∈ periodLattice J) :
    (d : ℂ) * z ∈ periodLattice (positiveDiagonalPeriodHodge J d hd) := by
  obtain ⟨m,n,rfl⟩ := (periodLattice_mem_iff J z).mp hz
  rw [periodLattice_mem_iff, positiveDiagonalPeriodHodge_period]
  refine ⟨(d : ℤ)*m,n,?_⟩
  push_cast
  ring

/-- Exact cyclic preimage, not merely a containment of period lattices. -/
theorem positiveDiagonalPeriod_lattice_preimage (z : ℂ) :
    (d : ℂ) * z ∈ periodLattice (positiveDiagonalPeriodHodge J d hd) ↔
    ∃ m : ℤ, z - (m : ℂ)/(d : ℂ) ∈ periodLattice J := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  constructor
  · intro hz
    obtain ⟨m,n,he⟩ := (periodLattice_mem_iff _ _).mp hz
    rw [positiveDiagonalPeriodHodge_period] at he
    refine ⟨m,(periodLattice_mem_iff J _).mpr ⟨0,n,?_⟩⟩
    push_cast at he ⊢
    field_simp [hdC]
    linear_combination he
  · rintro ⟨m,hm⟩
    obtain ⟨a,b,he⟩ := (periodLattice_mem_iff J _).mp hm
    rw [periodLattice_mem_iff, positiveDiagonalPeriodHodge_period]
    refine ⟨(d : ℤ)*a+m,b,?_⟩
    push_cast at he ⊢
    have hh := congrArg (fun w : ℂ => (d : ℂ)*w) he
    field_simp [hdC] at hh
    linear_combination hh

/-- Uniformization after the actual z↦d*z map. -/
def positiveDiagonalPeriodUniformization :
    ℂ →+ (model (positiveDiagonalPeriodHodge J d hd)).toAffine.Point where
  toFun z := uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((d : ℂ)*z)
  map_zero' := by simp
  map_add' z w := by rw [mul_add,map_add]

theorem positiveDiagonalPeriodUniformization_kernel (z : ℂ) :
    positiveDiagonalPeriodUniformization J d hd z = 0 ↔
    ∃ m : ℤ, z - (m : ℂ)/(d : ℂ) ∈ periodLattice J := by
  change uniformizationAddHom _ _ = 0 ↔ _
  rw [uniformizationAddHom_eq_zero_iff]
  exact positiveDiagonalPeriod_lattice_preimage J d hd z

/-- The descended additive point-group homomorphism. Algebraicity is NOT
asserted; that is the next required producer before cyclic scheme descent. -/
def positiveDiagonalPeriodCurvePointHom :
    (model J).toAffine.Point →+
      (model (positiveDiagonalPeriodHodge J d hd)).toAffine.Point :=
  (QuotientAddGroup.lift (periodPair J).lattice.toAddSubgroup
    (positiveDiagonalPeriodUniformization J d hd) (by
      intro z hz
      change positiveDiagonalPeriodUniformization J d hd z = 0
      change uniformizationAddHom _ _ = 0
      rw [uniformizationAddHom_eq_zero_iff]
      exact positiveDiagonalPeriod_lattice J d hd z hz)).comp
    (torusAddEquivCurve J).symm.toAddMonoidHom

theorem positiveDiagonalPeriodCurvePointHom_uniformization (z : ℂ) :
    positiveDiagonalPeriodCurvePointHom J d hd (uniformizationAddHom J z) =
      uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((d : ℂ)*z) := by
  have he : torusAddEquivCurve J (QuotientAddGroup.mk z) = uniformizationAddHom J z := rfl
  rw [← he]
  simp only [positiveDiagonalPeriodCurvePointHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, QuotientAddGroup.lift_mk]
  rfl

theorem positiveDiagonalPeriodCurvePointHom_surjective :
    Function.Surjective (positiveDiagonalPeriodCurvePointHom J d hd) := by
  intro P
  obtain ⟨z,rfl⟩ := uniformizationAddHom_surjective (positiveDiagonalPeriodHodge J d hd) P
  refine ⟨uniformizationAddHom J (z/(d:ℂ)),?_⟩
  rw [positiveDiagonalPeriodCurvePointHom_uniformization,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))]

/-- Ordered higher first label: the kernel is the FIRST period direction. -/
theorem positiveDiagonalPeriodCurvePointHom_first (n : ℕ) (hn : 0 < n) :
    positiveDiagonalPeriodCurvePointHom J d hd
      (uniformizationAddHom J (1/((d:ℂ)*(n:ℂ)))) =
    uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) (1/(n:ℂ)) := by
  rw [positiveDiagonalPeriodCurvePointHom_uniformization]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd),
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]

/-- The marked second output is [d] times the quotient image of the
original second section, exactly the existing outgoing convention. -/
theorem positiveDiagonalPeriodCurvePointHom_second (n : ℕ) (hn : 0 < n) :
    positiveDiagonalPeriodCurvePointHom J d hd
      (d • uniformizationAddHom J (period J/((d:ℂ)*(n:ℂ)))) =
    uniformizationAddHom (positiveDiagonalPeriodHodge J d hd)
      (period (positiveDiagonalPeriodHodge J d hd)/(n:ℂ)) := by
  rw [← map_nsmul, positiveDiagonalPeriodCurvePointHom_uniformization,
    positiveDiagonalPeriodHodge_period]
  congr 1
  simp only [nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd),
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]

/-- Literal point-group kernel, before any claim of algebraicity. -/
theorem positiveDiagonalPeriodCurvePointHom_kernel
    (P : (model J).toAffine.Point) :
    positiveDiagonalPeriodCurvePointHom J d hd P = 0 ↔
      ∃ m : ℤ, P = m • uniformizationAddHom J (1/(d:ℂ)) := by
  obtain ⟨z,rfl⟩ := uniformizationAddHom_surjective J P
  rw [positiveDiagonalPeriodCurvePointHom_uniformization,
    uniformizationAddHom_eq_zero_iff]
  change (d:ℂ)*z ∈ periodLattice (positiveDiagonalPeriodHodge J d hd) ↔ _
  rw [positiveDiagonalPeriod_lattice_preimage]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have hz : uniformizationAddHom J (z-(m:ℂ)/(d:ℂ)) = 0 :=
      (uniformizationAddHom_eq_zero_iff J _).mpr hm
    rw [map_sub,sub_eq_zero] at hz
    rw [hz,←map_zsmul]
    congr 1
    simp only [zsmul_eq_mul]
    ring
  · rintro ⟨m,hm⟩
    refine ⟨m,(uniformizationAddHom_eq_zero_iff J _).mp ?_⟩
    rw [map_sub,hm,←map_zsmul]
    have he : m • (1/(d:ℂ)) = (m:ℂ)/(d:ℂ) := by
      simp only [zsmul_eq_mul]
      ring
    rw [he,sub_self]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriod_lattice_preimage
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodCurvePointHom_uniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodCurvePointHom_surjective

#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodCurvePointHom_first
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodCurvePointHom_second
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodCurvePointHom_kernel
