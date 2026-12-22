import RequestProject.Reuse.HomogeneousLocalizationMapCompat
import RequestProject.Vasiu.WeierstrassCubicScalingAlgebra
import RequestProject.Vasiu.WeierstrassCubicScalingLocalizationCore

/-!
# Homogeneous localization maps used by pure scaling

The denominator on the transformed Y-chart is the exact image `u³Y`.
Keeping that denominator, rather than replacing it prematurely by `Y`, lets
the standard homogeneous-localization map and the actual product-chart
transitions supply every overlap identity.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A]
variable (W V : WeierstrassCurve A)
variable (f : CoordinateRing W →+* CoordinateRing V)
variable (hf : ∀ n a, a ∈ degree W n → f a ∈ degree V n)

private theorem scaling_powers_le (s : CoordinateRing W) (t : CoordinateRing V)
    (hst : f s = t) : Submonoid.powers s ≤ (Submonoid.powers t).comap f := by
  rintro a ⟨n, rfl⟩
  change f (s ^ n) ∈ Submonoid.powers t
  rw [map_pow, hst]
  exact ⟨n, rfl⟩

/-- A degree-preserving map on the actual homogeneous localizations. -/
def scalingAwayMap (s : CoordinateRing W) (t : CoordinateRing V) (hst : f s = t) :
    Away (degree W) s →+* Away (degree V) t :=
  HomogeneousLocalization.mapV428 (degree W) (degree V) f
    (scaling_powers_le W V f s t hst) hf

theorem scalingAwayMap_mk (s : CoordinateRing W) (t : CoordinateRing V)
    (hst : f s = t) (n : ℕ) (a : degree W n) (i : ℕ)
    (hi : s ^ i ∈ degree W n) :
    scalingAwayMap W V f hf s t hst
      (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := degree V) (x := Submonoid.powers t)
          ⟨n, ⟨f a, hf _ _ a.property⟩,
            ⟨t ^ i, by simpa only [map_pow, hst] using! hf _ _ hi⟩,
            ⟨i, rfl⟩⟩ := by
  rw [scalingAwayMap, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
  · rfl
  · rfl
  · change f (s ^ i) = t ^ i
    rw [map_pow, hst]

theorem scalingAwayMap_fromZeroRingHom
    (hbase : ∀ a : A, f (quotientMap W (MvPolynomial.C a)) =
      quotientMap V (MvPolynomial.C a))
    (s : CoordinateRing W) (t : CoordinateRing V) (hst : f s = t) (a : A) :
    scalingAwayMap W V f hf s t hst
      (fromZeroRingHom (degree W) (Submonoid.powers s) (degreeZeroEquiv W a)) =
        fromZeroRingHom (degree V) (Submonoid.powers t) (degreeZeroEquiv V a) := by
  change scalingAwayMap W V f hf s t hst
    (HomogeneousLocalization.mk ⟨0, degreeZeroEquiv W a, 1, one_mem _⟩) =
      HomogeneousLocalization.mk (𝒜 := degree V) (x := Submonoid.powers t)
        ⟨0, degreeZeroEquiv V a, 1, one_mem _⟩
  rw [scalingAwayMap, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
  · rfl
  · exact hbase a
  · exact map_one f

/-- The localization map commutes with the actual product-chart transitions. -/
theorem scalingAwayMap_comp_awayMap {e : ℕ}
    (s r : CoordinateRing W) (t v : CoordinateRing V)
    (hs : f s = t) (hr : f r = v) (hdeg : r ∈ degree W e) :
    (scalingAwayMap W V f hf (s * r) (t * v) (by rw [map_mul, hs, hr])).comp
        (awayMap (degree W) hdeg (rfl : s * r = s * r)) =
      (awayMap (degree V)
        (show v ∈ degree V e from by simpa only [hr] using! hf _ _ hdeg)
        (rfl : t * v = t * v)).comp (scalingAwayMap W V f hf s t hs) := by
  exact ScalingLocalizationCore.mapAway_comp_awayMap
    (degree W) (degree V) f hf s r t v hs hr hdeg

variable (e : CoordinateRing W ≃ₐ[A] CoordinateRing V)
variable (he : ∀ n a, a ∈ degree W n → e a ∈ degree V n)
variable (hei : ∀ n a, a ∈ degree V n → e.symm a ∈ degree W n)

/-- A graded equivalence induces an equivalence of the actual chart rings. -/
def scalingAwayEquiv (s : CoordinateRing W) (t : CoordinateRing V) (hst : e s = t) :
    Away (degree W) s ≃+* Away (degree V) t where
  __ := scalingAwayMap W V e.toRingEquiv.toRingHom he s t hst
  invFun := scalingAwayMap V W e.symm.toRingEquiv.toRingHom hei t s
    (by
      change e.symm t = s
      rw [← hst]
      exact e.symm_apply_apply s)
  left_inv x := by
    obtain ⟨p, rfl⟩ := HomogeneousLocalization.mk_surjective x
    simp only [scalingAwayMap, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
    apply congrArg HomogeneousLocalization.mk
    refine NumDenSameDeg.ext (Submonoid.powers s) ?_ ?_ ?_
    · rfl
    · exact e.symm_apply_apply p.num
    · exact e.symm_apply_apply p.den
  right_inv x := by
    obtain ⟨p, rfl⟩ := HomogeneousLocalization.mk_surjective x
    simp only [scalingAwayMap, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
    apply congrArg HomogeneousLocalization.mk
    refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
    · rfl
    · exact e.apply_symm_apply p.num
    · exact e.apply_symm_apply p.den

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.scalingAwayMap_comp_awayMap
#print axioms VasiuICM.WeierstrassCubic.scalingAwayEquiv
