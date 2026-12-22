import RequestProject.Vasiu.PrincipalDifferentCodifferent
import RequestProject.Vasiu.WholeBasisIntegralTraceRepresentation

/-! Honest intermediate integral trace adjoint. Native different=(h), actual
fraction fields and integral closure are inputs; trace-integrality and both
bijectivity directions are proved, not assumed. -/
noncomputable section
universe u v w z t
open scoped nonZeroDivisors
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
  (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [Algebra P B] [Module.Finite P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F] [IsIntegralClosure B P F]
  (h : B) (hd : differentIdeal P B = Ideal.span {h})

 def scaledTraceCoefficient (a c : B) : P :=
  Classical.choose (scaled_trace_integral P B E F h hd a c)

 theorem scaledTraceCoefficient_spec (a c : B) :
    algebraMap P E (scaledTraceCoefficient P B E F h hd a c) =
      Algebra.trace E F ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) :=
  Classical.choose_spec (scaled_trace_integral P B E F h hd a c)

 private theorem scaledTraceCoefficient_add_right (a c d : B) :
    scaledTraceCoefficient P B E F h hd a (c+d) =
      scaledTraceCoefficient P B E F h hd a c + scaledTraceCoefficient P B E F h hd a d := by
  apply IsFractionRing.injective P E
  simp only [map_add, scaledTraceCoefficient_spec, mul_add]

 private theorem scaledTraceCoefficient_add_left (a b c : B) :
    scaledTraceCoefficient P B E F h hd (a+b) c =
      scaledTraceCoefficient P B E F h hd a c + scaledTraceCoefficient P B E F h hd b c := by
  apply IsFractionRing.injective P E
  simp only [map_add, scaledTraceCoefficient_spec, add_div, add_mul]

 private theorem scaledTraceCoefficient_smul_right (a c : B) (k : P) :
    scaledTraceCoefficient P B E F h hd a (k • c) =
      k * scaledTraceCoefficient P B E F h hd a c := by
  apply IsFractionRing.injective P E
  rw [map_mul, scaledTraceCoefficient_spec, scaledTraceCoefficient_spec]
  have he : (algebraMap B F a / algebraMap B F h) * algebraMap B F (k • c) =
      k • ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) := by
    have hk : algebraMap B F (k • c) = k • algebraMap B F c :=
      ((Algebra.linearMap B F).restrictScalars P).map_smul k c
    rw [hk]
    exact mul_smul_comm _ _ _
  rw [he]
  simpa only [Algebra.smul_def, LinearMap.restrictScalars_apply] using!
    ((Algebra.trace E F).restrictScalars P).map_smul k
      ((algebraMap B F a / algebraMap B F h) * algebraMap B F c)

 private theorem scaledTraceCoefficient_smul_left (a c : B) (k : P) :
    scaledTraceCoefficient P B E F h hd (k • a) c =
      k * scaledTraceCoefficient P B E F h hd a c := by
  apply IsFractionRing.injective P E
  rw [map_mul, scaledTraceCoefficient_spec, scaledTraceCoefficient_spec]
  have he : (algebraMap B F (k • a) / algebraMap B F h) * algebraMap B F c =
      k • ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) := by
    have hk : algebraMap B F (k • a) = k • algebraMap B F a :=
      ((Algebra.linearMap B F).restrictScalars P).map_smul k a
    rw [hk, smul_div_assoc, smul_mul_assoc]
  rw [he]
  simpa only [Algebra.smul_def, LinearMap.restrictScalars_apply] using!
    ((Algebra.trace E F).restrictScalars P).map_smul k
      ((algebraMap B F a / algebraMap B F h) * algebraMap B F c)

 def principalDifferentTraceAdjoint : B →ₗ[P] (B →ₗ[P] P) where
  toFun a :=
    { toFun := scaledTraceCoefficient P B E F h hd a
      map_add' := scaledTraceCoefficient_add_right P B E F h hd a
      map_smul' := fun k c => scaledTraceCoefficient_smul_right P B E F h hd a c k }
  map_add' a b := LinearMap.ext (scaledTraceCoefficient_add_left P B E F h hd a b)
  map_smul' k a := LinearMap.ext (fun c => scaledTraceCoefficient_smul_left P B E F h hd a c k)

 theorem principalDifferentTraceAdjoint_apply (a c : B) :
    algebraMap P E (principalDifferentTraceAdjoint P B E F h hd a c) =
      Algebra.trace E F ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) :=
  scaledTraceCoefficient_spec P B E F h hd a c

 theorem principalDifferentTraceAdjoint_bijective
    {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)
    (hne : h ≠ 0) : Function.Bijective (principalDifferentTraceAdjoint P B E F h hd) := by
  constructor
  · intro a c hac
    have he : algebraMap B F a / algebraMap B F h =
        algebraMap B F c / algebraMap B F h := by
      apply wholeBasis_trace_separates P B E F b
      intro d
      rw [← principalDifferentTraceAdjoint_apply P B E F h hd a d,
        ← principalDifferentTraceAdjoint_apply P B E F h hd c d, hac]
    have hh : algebraMap B F h ≠ 0 := by
      simpa only [map_zero] using! (IsFractionRing.injective B F).ne hne
    exact (IsFractionRing.injective B F) ((div_left_inj' hh).mp he)
  · intro ell
    obtain ⟨x,hx⟩ := exists_wholeBasis_traceRepresentative P B E F b ell
    have hi : ∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈
        (algebraMap P E).range := fun c => ⟨ell c,(hx c).symm⟩
    obtain ⟨a,ha⟩ := (traceIntegral_iff_scaled_element P B E F h hd x).mp hi
    refine ⟨a,LinearMap.ext fun c => ?_⟩
    apply IsFractionRing.injective P E
    rw [principalDifferentTraceAdjoint_apply, ha, hx]

 def principalDifferentTraceEquiv
    {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)
    (hne : h ≠ 0) : B ≃ₗ[P] (B →ₗ[P] P) :=
  LinearEquiv.ofBijective (principalDifferentTraceAdjoint P B E F h hd)
    (principalDifferentTraceAdjoint_bijective P B E F h hd b hne)

 theorem principalDifferentTraceEquiv_apply
    {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)
    (hne : h ≠ 0) (a c : B) :
    algebraMap P E (principalDifferentTraceEquiv P B E F h hd b hne a c) =
      Algebra.trace E F ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) :=
  principalDifferentTraceAdjoint_apply P B E F h hd a c

end VasiuICM
#print axioms VasiuICM.principalDifferentTraceEquiv
#print axioms VasiuICM.principalDifferentTraceEquiv_apply
