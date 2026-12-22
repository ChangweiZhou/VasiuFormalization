import RequestProject.Vasiu.DeuringThreeNegativeKernelEvaluation
import RequestProject.Vasiu.DeuringThreeLocalOriginKernelIdeal

/-! The literal H-local kernel quotient and its two actual evaluations. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

def originKernelIdeal : Ideal (LocalizedOrigin a b) :=
  Ideal.span ({originLocalizedU a b} : Set (LocalizedOrigin a b))
abbrev OriginKernelQuotient := LocalizedOrigin a b ⧸ originKernelIdeal a b

def originKernelQuotientMap : LocalizedOrigin a b →+* OriginKernelQuotient a b :=
  Ideal.Quotient.mk (originKernelIdeal a b)
def originKernelBase : K →+* OriginKernelQuotient a b :=
  (originKernelQuotientMap a b).comp (originLocalizedBase a b)
def originKernelV : OriginKernelQuotient a b :=
  originKernelQuotientMap a b (originLocalizedV a b)

@[simp] theorem originKernelQuotientMap_U :
    originKernelQuotientMap a b (originLocalizedU a b) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem mapped_origin_relation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c d u v : R)
    (hs : v * originG c d u v = u ^ 3) (hu : f u = 0) :
    f v + f d * (f v) ^ 2 = 0 := by
  have h := congrArg f hs
  simp only [originG, map_mul, map_add, map_one, map_pow, hu,
    mul_zero, add_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] at h
  linear_combination h

theorem originKernelV_relation :
    originKernelV a b + originKernelBase a b b * originKernelV a b ^ 2 = 0 := by
  exact mapped_origin_relation (originKernelQuotientMap a b)
    (originLocalizedBase a b a) (originLocalizedBase a b b)
    (originLocalizedU a b) (originLocalizedV a b)
    (originLocalized_source_equation a b) (originKernelQuotientMap_U a b)

def originKernelEvaluation : OriginKernelQuotient a b →+* K :=
  Ideal.Quotient.lift (originKernelIdeal a b) (originEvaluation a b) (by
    change originKernelIdeal a b ≤ RingHom.ker (originEvaluation a b)
    apply Ideal.span_le.mpr
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    change originEvaluation a b (originLocalizationMap a b (affineU (sourceCurve a b))) = 0
    rw [originEvaluation_map, yOriginRingHom_U])

def negativeOriginKernelEvaluation : OriginKernelQuotient a b →+* K :=
  Ideal.Quotient.lift (originKernelIdeal a b) (negativeKernelEvaluation a b) (by
    change originKernelIdeal a b ≤ RingHom.ker (negativeKernelEvaluation a b)
    apply Ideal.span_le.mpr
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    change negativeKernelEvaluation a b (originLocalizationMap a b (affineU (sourceCurve a b))) = 0
    rw [negativeKernelEvaluation_map, negativeKernelYEvaluation_U])

@[simp] theorem originKernelEvaluation_base (r : K) :
    originKernelEvaluation a b (originKernelBase a b r) = r := by
  change originEvaluation a b (originLocalizationMap a b
    ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)) r)) = r
  rw [originEvaluation_map, yOriginRingHom_base]
@[simp] theorem negativeOriginKernelEvaluation_base (r : K) :
    negativeOriginKernelEvaluation a b (originKernelBase a b r) = r := by
  change negativeKernelEvaluation a b (originLocalizationMap a b
    ((algebraMap K (YAffineRing (sourceCurve a b)) : K →+* YAffineRing (sourceCurve a b)) r)) = r
  rw [negativeKernelEvaluation_map, negativeKernelYEvaluation_base]
@[simp] theorem originKernelEvaluation_V :
    originKernelEvaluation a b (originKernelV a b) = 0 := by
  change originEvaluation a b (originLocalizationMap a b (affineV (sourceCurve a b))) = 0
  rw [originEvaluation_map, yOriginRingHom_V]
@[simp] theorem negativeOriginKernelEvaluation_V :
    negativeOriginKernelEvaluation a b (originKernelV a b) = -b⁻¹ := by
  change negativeKernelEvaluation a b (originLocalizationMap a b (affineV (sourceCurve a b))) = _
  rw [negativeKernelEvaluation_map, negativeKernelYEvaluation_V]

theorem originKernelQuotient_ringHom_ext {S : Type u} [CommRing S]
    (f g : OriginKernelQuotient a b →+* S)
    (hb : ∀ r, f (originKernelBase a b r) = g (originKernelBase a b r))
    (hv : f (originKernelV a b) = g (originKernelV a b)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (originDenominator a b))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      exact hb r
    · change f (originKernelQuotientMap a b (originLocalizedU a b)) =
        g (originKernelQuotientMap a b (originLocalizedU a b))
      rw [originKernelQuotientMap_U, map_zero, map_zero]
  · exact hv

#print axioms originKernelV_relation
#print axioms originKernelQuotient_ringHom_ext
#print axioms originKernelEvaluation_base
#print axioms negativeOriginKernelEvaluation_V
end VasiuICM.DeuringThreeCandidate
