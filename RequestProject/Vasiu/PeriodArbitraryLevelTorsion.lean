import RequestProject.Vasiu.StandardModularMarkedPeriodComparison
import RequestProject.Vasiu.WeierstrassCubicGeometricBasisSections

/-! Actual ordered period basis at EVERY positive integer level, retaining
integer-coordinate formulas. This supplies higher markings, not an action
defined by transport and not merely a residual level-three comparison. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass
variable (J : HodgeDomain) (N : ℕ) (hN : 0 < N)

 def periodLevelPoint (a b : ℤ) : (model J).toAffine.Point :=
  uniformizationAddHom J (((a:ℂ)+(b:ℂ)*period J)/(N:ℂ))

include hN in
 theorem periodLevelPoint_eq_zero_iff (a b : ℤ) :
    periodLevelPoint J N a b = 0 ↔ (N:ℤ) ∣ a ∧ (N:ℤ) ∣ b := by
  rw [periodLevelPoint,uniformizationAddHom_eq_zero_iff]
  change (((a:ℂ)+(b:ℂ)*period J)/(N:ℂ) ∈ periodLattice J) ↔ _
  rw [periodLattice_mem_iff]
  constructor
  · rintro ⟨m,n,he⟩
    have he' : (a:ℂ)+(b:ℂ)*period J = ((N:ℤ)*m:ℤ) + ((N:ℤ)*n:ℤ)*period J := by
      have hh := (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN) : (N:ℂ) ≠ 0)).mp he
      push_cast
      linear_combination -hh
    obtain ⟨hm,hn⟩ := period_coefficients_unique J a b ((N:ℤ)*m) ((N:ℤ)*n) he'
    exact ⟨⟨m,hm⟩,⟨n,hn⟩⟩
  · rintro ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩
    refine ⟨m,n,?_⟩
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)]
    <;> ring

 theorem periodLevelPoint_sub (a b c e : ℤ) :
    periodLevelPoint J N (a-c) (b-e) = periodLevelPoint J N a b - periodLevelPoint J N c e := by
  unfold periodLevelPoint
  rw [← map_sub]
  congr 1
  push_cast
  ring

 theorem periodLevelPoint_add (a b c e : ℤ) :
    periodLevelPoint J N (a+c) (b+e) = periodLevelPoint J N a b + periodLevelPoint J N c e := by
  unfold periodLevelPoint
  rw [← map_add]
  congr 1
  push_cast
  ring

include hN in
 theorem periodLevelPoint_eq_iff (a b c e : ℤ) :
    periodLevelPoint J N a b = periodLevelPoint J N c e ↔
      (N:ℤ) ∣ a-c ∧ (N:ℤ) ∣ b-e := by
  rw [← sub_eq_zero,← periodLevelPoint_sub,periodLevelPoint_eq_zero_iff J N hN]

include hN in
 theorem periodLevelPoint_congr {a b c e : ℤ}
    (ha : (a : ZMod N) = c) (hb : (b : ZMod N) = e) :
    periodLevelPoint J N a b = periodLevelPoint J N c e := by
  rw [periodLevelPoint_eq_iff J N hN]
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a-c) N).mp
    rw [Int.cast_sub,ha,sub_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-e) N).mp
    rw [Int.cast_sub,hb,sub_self]

include hN in
 theorem periodLevelPoint_nsmul (a b : ℤ) : N • periodLevelPoint J N a b = 0 := by
  rw [periodLevelPoint,← map_nsmul,uniformizationAddHom_eq_zero_iff]
  change N • (((a:ℂ)+(b:ℂ)*period J)/(N:ℂ)) ∈ periodLattice J
  rw [periodLattice_mem_iff]
  refine ⟨a,b,?_⟩
  simp only [nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)]
  <;> ring

include hN in
 theorem periodLevelPoint_spans (P : (model J).toAffine.Point) (hP : N • P = 0) :
    ∃ a b : ℤ, periodLevelPoint J N a b = P := by
  obtain ⟨z,rfl⟩ := uniformizationAddHom_surjective J P
  rw [← map_nsmul,uniformizationAddHom_eq_zero_iff] at hP
  change N • z ∈ periodLattice J at hP
  obtain ⟨a,b,he⟩ := (periodLattice_mem_iff J _).mp hP
  refine ⟨a,b,?_⟩
  unfold periodLevelPoint
  congr 1
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))).mpr
  simpa only [nsmul_eq_mul,mul_one,mul_comm] using! he

 def periodLevelTorsionMap : (ZMod N × ZMod N) →+
    Submodule.torsionBy ℤ (model J).toAffine.Point (N:ℤ) where
  toFun x := ⟨periodLevelPoint J N x.1.val x.2.val,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]
    exact periodLevelPoint_nsmul J N hN _ _⟩
  map_zero' := by
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    apply Subtype.ext
    exact (periodLevelPoint_eq_zero_iff J N hN _ _).mpr (by simp)
  map_add' x y := by
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    apply Subtype.ext
    change periodLevelPoint J N _ _ = periodLevelPoint J N _ _ + periodLevelPoint J N _ _
    rw [← periodLevelPoint_add]
    apply periodLevelPoint_congr J N hN <;> simp

 theorem periodLevelTorsionMap_intCast (a b : ℤ) :
    (periodLevelTorsionMap J N hN ((a:ZMod N),(b:ZMod N))).val = periodLevelPoint J N a b := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply periodLevelPoint_congr J N hN <;> simp

 theorem periodLevelTorsionMap_bijective : Function.Bijective (periodLevelTorsionMap J N hN) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  constructor
  · intro x y h
    have hh := congrArg Subtype.val h
    obtain ⟨ha,hb⟩ := (periodLevelPoint_eq_iff J N hN _ _ _ _).mp hh
    apply Prod.ext
    · have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ha
      exact sub_eq_zero.mp (by simpa using! hc)
    · have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hb
      exact sub_eq_zero.mp (by simpa using! hc)
  · intro P
    have hp : N • P.val = 0 := by
      simpa only [Submodule.mem_torsionBy_iff,natCast_zsmul] using! P.property
    obtain ⟨a,b,hab⟩ := periodLevelPoint_spans J N hN P.val hp
    refine ⟨((a:ZMod N),(b:ZMod N)),Subtype.ext ?_⟩
    exact (periodLevelTorsionMap_intCast J N hN a b).trans hab

 def periodLevelTorsionEquiv : (ZMod N × ZMod N) ≃+
    Submodule.torsionBy ℤ (model J).toAffine.Point (N:ℤ) :=
  AddEquiv.ofBijective (periodLevelTorsionMap J N hN) (periodLevelTorsionMap_bijective J N hN)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelTorsionEquiv
