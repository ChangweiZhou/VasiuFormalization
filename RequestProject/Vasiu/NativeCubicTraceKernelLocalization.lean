import RequestProject.Vasiu.NativeCubicTraceOriginLocalizedGeometry
import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodIdeal
import RequestProject.Vasiu.NativeYOriginPullbackQuotient

/-! Actual further origin localization: the linear coefficient is inverted,
not assumed to be a unit. This gives the scheme-theoretic origin ideal.
The global kernel-chart gluing is a separate theorem. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic

section AwayKernel
variable {R K : Type u} [CommRing R] [CommRing K]

theorem awayLift_ker_principal (ε : R →+* K) (t u : R)
    (ht : IsUnit (ε t)) (hker : RingHom.ker ε = Ideal.span {u}) :
    RingHom.ker (Localization.awayLift ε t ht) =
      Ideal.span ({algebraMap R (Localization.Away t) u} : Set (Localization.Away t)) := by
  let I : Ideal (Localization.Away t) := Ideal.span {algebraMap R (Localization.Away t) u}
  have hmap (r : R) : Localization.awayLift ε t ht
      (algebraMap R (Localization.Away t) r) = ε r :=
    IsLocalization.Away.lift_eq t ht r
  have hu : ε u = 0 := by
    change u ∈ RingHom.ker ε
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply le_antisymm
  · intro z hz
    change Localization.awayLift ε t ht z = 0 at hz
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj t z
    have har : ε r = 0 := by
      have h := congrArg (Localization.awayLift ε t ht) hr
      simp only [map_mul, map_pow, hmap, hz, zero_mul] at h
      exact h.symm
    have hrmem : r ∈ Ideal.span ({u} : Set R) := by
      rw [← hker]
      exact har
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hrmem
    have hri : algebraMap R (Localization.Away t) r ∈ I := by
      rw [hk, map_mul]
      exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))
    have hzi : z * algebraMap R (Localization.Away t) (t ^ n) ∈ I := by
      rw [map_pow, hr]
      exact hri
    have hd : IsUnit (algebraMap R (Localization.Away t) (t ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit t).pow n
    obtain ⟨d, hd⟩ := hd
    rw [← hd] at hzi
    simpa only [mul_assoc, Units.mul_inv, mul_one] using! I.mul_mem_right (↑d⁻¹) hzi
  · apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    change Localization.awayLift ε t ht (algebraMap R (Localization.Away t) u) = 0
    rw [hmap, hu]
end AwayKernel

section TraceCoefficient
variable {R K : Type u} [CommRing R] [Field K]
  (ε : R →+* K) (u D A B q : R)

def traceOriginLinearCoefficient : TraceOriginLocalized u D B :=
  traceOriginLocalizationMap u D B (q * (D + u^2*A)) * traceOriginInverse u D B

theorem traceOriginOutputU_factor :
    traceOriginOutputU u D A B q =
      traceOriginLocalizationMap u D B u * traceOriginLinearCoefficient u D A B q := by
  simp only [traceOriginOutputU, traceOriginLinearCoefficient, map_mul]
  ring

theorem traceOriginInverse_evaluation (hu : ε u = 0) (hD : ε D = 1) :
    traceOriginLocalizedEvaluation ε u D B hu hD (traceOriginInverse u D B) = 1 := by
  have h := IsLocalization.Away.mul_invSelf (traceOriginDenominator u D B)
    (S := TraceOriginLocalized u D B)
  have he := congrArg (traceOriginLocalizedEvaluation ε u D B hu hD) h
  change traceOriginLocalizedEvaluation ε u D B hu hD
    (traceOriginLocalizationMap u D B (traceOriginDenominator u D B) * traceOriginInverse u D B) =
      traceOriginLocalizedEvaluation ε u D B hu hD 1 at he
  simpa only [map_mul, map_one, traceOriginLocalizedEvaluation_map,
    traceOriginDenominator_evaluation ε u D B hu hD, one_mul] using he

theorem traceOriginLinearCoefficient_evaluation (hu : ε u = 0) (hD : ε D = 1) :
    traceOriginLocalizedEvaluation ε u D B hu hD
      (traceOriginLinearCoefficient u D A B q) = ε q := by
  simp only [traceOriginLinearCoefficient, map_mul, traceOriginLocalizedEvaluation_map,
    map_add, map_pow, hu, hD, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    add_zero, mul_one, traceOriginInverse_evaluation ε u D B hu hD]

abbrev TraceOriginKernelLocalized := Localization.Away (traceOriginLinearCoefficient u D A B q)

def traceOriginKernelEvaluation (hu : ε u = 0) (hD : ε D = 1) (hq : ε q ≠ 0) :
    TraceOriginKernelLocalized u D A B q →+* K :=
  Localization.awayLift (traceOriginLocalizedEvaluation ε u D B hu hD)
    (traceOriginLinearCoefficient u D A B q)
    (by rw [traceOriginLinearCoefficient_evaluation ε u D A B q hu hD]
        exact isUnit_iff_ne_zero.mpr hq)

theorem traceOriginKernelEvaluation_ker (hu : ε u = 0) (hD : ε D = 1)
    (hq : ε q ≠ 0) (hker : RingHom.ker ε = Ideal.span {u}) :
    RingHom.ker (traceOriginKernelEvaluation ε u D A B q hu hD hq) =
      Ideal.span ({(algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
        (traceOriginLocalizationMap u D B u))} : Set (TraceOriginKernelLocalized u D A B q)) := by
  have ht : IsUnit ((traceOriginLocalizedEvaluation ε u D B hu hD)
      (traceOriginLinearCoefficient u D A B q)) := by
    rw [traceOriginLinearCoefficient_evaluation ε u D A B q hu hD]
    exact isUnit_iff_ne_zero.mpr hq
  have hfirst : RingHom.ker (traceOriginLocalizedEvaluation ε u D B hu hD) =
      Ideal.span ({traceOriginLocalizationMap u D B u} : Set (TraceOriginLocalized u D B)) :=
    awayLift_ker_principal ε (traceOriginDenominator u D B) u
      (by rw [traceOriginDenominator_evaluation ε u D B hu hD]; exact isUnit_one) hker
  exact awayLift_ker_principal (traceOriginLocalizedEvaluation ε u D B hu hD)
    (traceOriginLinearCoefficient u D A B q) (traceOriginLocalizationMap u D B u) ht hfirst

/-- Both actual target origin coordinates generate exactly the original
source parameter ideal after the produced coefficient localization. -/
theorem traceOriginKernel_coordinateIdeal :
    Ideal.span ({(algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
        (traceOriginOutputU u D A B q)),
      (algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
        (traceOriginOutputV u D B q))} : Set (TraceOriginKernelLocalized u D A B q)) =
    Ideal.span ({(algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
        (traceOriginLocalizationMap u D B u))} : Set (TraceOriginKernelLocalized u D A B q)) := by
  let f := algebraMap (TraceOriginLocalized u D B) (TraceOriginKernelLocalized u D A B q)
  let a := f (traceOriginLocalizationMap u D B u)
  let c := f (traceOriginLinearCoefficient u D A B q)
  have hc : IsUnit c := IsLocalization.Away.algebraMap_isUnit _
  have hU : f (traceOriginOutputU u D A B q) = a*c := by
    rw [traceOriginOutputU_factor, map_mul]
  have hV : f (traceOriginOutputV u D B q) = a *
      (f (traceOriginLocalizationMap u D B q)^3 * a^2 * f (traceOriginInverse u D B)) := by
    simp only [traceOriginOutputV, map_mul, map_pow]
    dsimp [a]
    ring
  change Ideal.span {f (traceOriginOutputU u D A B q), f (traceOriginOutputV u D B q)} =
    Ideal.span {a}
  rw [hU, hV]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    obtain ⟨v, hv⟩ := hc
    have h := (Ideal.span ({a*c, a * (f (traceOriginLocalizationMap u D B q)^3 * a^2 *
      f (traceOriginInverse u D B))} : Set (TraceOriginKernelLocalized u D A B q))).mul_mem_right
      (↑v⁻¹) (Ideal.subset_span (Set.mem_insert _ _))
    rw [← hv] at h ⊢
    simpa only [mul_assoc, Units.mul_inv, mul_one] using! h
end TraceCoefficient
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.awayLift_ker_principal
#print axioms VasiuICM.WeierstrassCubic.traceOriginKernel_coordinateIdeal
#print axioms VasiuICM.WeierstrassCubic.traceOriginKernelEvaluation_ker
