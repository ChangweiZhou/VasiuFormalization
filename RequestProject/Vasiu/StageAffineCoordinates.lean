import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver
import RequestProject.Vasiu.WeierstrassCubicOriginPreservingAffineRestriction
import RequestProject.Vasiu.OriginalCoefficientPointHom
import RequestProject.Crystalline.IntrinsicTorsionDivisibility
import Mathlib.Algebra.Category.Ring.Epi

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Affine coordinates on a prescribed Drinfeld stage

The two marked sections over the stage at level `N` (with `3 ∣ N`) avoid the origin, because a
multiple of each is an affine section. So they have affine coordinates in the stage ring, and these
four functions generate the stage ring over the level-three coordinate ring.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic

/-- A section with an affine image under an origin-preserving map avoids the origin. -/
theorem range_subset_affine_of_comp {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of A)) (P : T ⟶ projectiveScheme W)
    (hP : P ≫ structureMorphism W = t) (m : projectiveScheme W ⟶ projectiveScheme W)
    (hm : yOriginSection W ≫ m = yOriginSection W) (f : AffineCoordinateRing W →ₐ[A] A)
    (h : P ≫ m = t ≫ affineAlgSection W f) :
    Set.range P ⊆ Set.range (WeierstrassCubic.affineChartInclusion W) := by
  rintro _ ⟨x, rfl⟩
  apply Scheme.Hom.mem_opensRange.mp
  apply (mem_affineChart_iff_not_mem_origin_range W (P x)).mpr
  rintro ⟨a, ha⟩
  have hat : a = t x := by
    have h1 := congrArg (structureMorphism W) ha
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hP, yOriginSection_over] at h1
    exact h1
  have h2 : (P ≫ m) x = yOriginSection W a := by
    rw [Scheme.Hom.comp_apply, ← ha, ← Scheme.Hom.comp_apply, hm]
  rw [h, Scheme.Hom.comp_apply, ← hat] at h2
  apply (mem_affineChart_iff_not_mem_origin_range W (yOriginSection W a)).mp ?_ ⟨a, rfl⟩
  rw [← h2]
  exact Scheme.Hom.mem_opensRange.mpr ⟨Spec.map (CommRingCat.ofHom f.toRingHom) a, rfl⟩

namespace OriginalPrescribedDrinfeldAlgebra
variable {R : Type} [CommRing R] {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem exists_first_affine : ∃ γ : AffineCoordinateRing (universalCurve R) →+* D.carrier,
    Spec.map (CommRingCat.ofHom γ) ≫ WeierstrassCubic.affineChartInclusion (universalCurve R) = D.first.val := by
  have hr := range_subset_affine_of_comp (universalCurve R) D.baseMap D.first.val D.first.property
    ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN (i.val/3))
    (CommGroupSchemeOver.one_comp_mulByN _ _) _
    (((universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val _ _ _).symm.trans
      (D.first_lower.trans (congrArg (D.baseMap ≫ ·) (universalIntrinsicFirst_val R))))
  let g := IsOpenImmersion.lift (WeierstrassCubic.affineChartInclusion (universalCurve R)) D.first.val hr
  refine ⟨(Spec.preimage g).hom, ?_⟩
  change Spec.map (Spec.preimage g) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

theorem exists_second_affine : ∃ γ : AffineCoordinateRing (universalCurve R) →+* D.carrier,
    Spec.map (CommRingCat.ofHom γ) ≫ WeierstrassCubic.affineChartInclusion (universalCurve R) = D.second.val := by
  have hr := range_subset_affine_of_comp (universalCurve R) D.baseMap D.second.val D.second.property
    ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN (i.val/3))
    (CommGroupSchemeOver.one_comp_mulByN _ _) _
    (((universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val _ _ _).symm.trans
      (D.second_lower.trans (congrArg (D.baseMap ≫ ·) (universalIntrinsicSecond_val R))))
  let g := IsOpenImmersion.lift (WeierstrassCubic.affineChartInclusion (universalCurve R)) D.second.val hr
  refine ⟨(Spec.preimage g).hom, ?_⟩
  change Spec.map (Spec.preimage g) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

/-- The affine coordinates of the first marked section. -/
def firstAffine : AffineCoordinateRing (universalCurve R) →+* D.carrier := D.exists_first_affine.choose
/-- The affine coordinates of the second marked section. -/
def secondAffine : AffineCoordinateRing (universalCurve R) →+* D.carrier :=
  D.exists_second_affine.choose

theorem firstAffine_spec : Spec.map (CommRingCat.ofHom D.firstAffine) ≫
    WeierstrassCubic.affineChartInclusion (universalCurve R) = D.first.val := D.exists_first_affine.choose_spec
theorem secondAffine_spec : Spec.map (CommRingCat.ofHom D.secondAffine) ≫
    WeierstrassCubic.affineChartInclusion (universalCurve R) = D.second.val := D.exists_second_affine.choose_spec

theorem affine_base {γ : AffineCoordinateRing (universalCurve R) →+* D.carrier}
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (h : Spec.map (CommRingCat.ofHom γ) ≫ WeierstrassCubic.affineChartInclusion (universalCurve R) = P.val)
    (a : CoordinateRing R) :
    γ (algebraMap _ _ a) = algebraMap (CoordinateRing R) D.carrier a := by
  have h1 : P.val ≫ structureMorphism (universalCurve R) = D.baseMap := P.property
  rw [← h, Category.assoc, WeierstrassCubic.affineChartInclusion_over, D.baseMap_eq_spec, ← Spec.map_comp] at h1
  exact congrArg (fun f => f.hom a) (Spec.map_injective h1)

/-- A subring of the stage ring containing the level-three coordinate ring and the affine
coordinates of both marked sections is everything. -/
theorem subring_eq_top (S : Subring D.carrier)
    (h0 : ∀ a, algebraMap (CoordinateRing R) D.carrier a ∈ S)
    (hx1 : D.firstAffine (affineX _) ∈ S) (hy1 : D.firstAffine (affineY _) ∈ S)
    (hx2 : D.secondAffine (affineX _) ∈ S) (hy2 : D.secondAffine (affineY _) ∈ S) : S = ⊤ := by
  let _ : Algebra (CoordinateRing R) S :=
    ((algebraMap (CoordinateRing R) D.carrier).codRestrict S h0).toAlgebra
  have hfin : (S.subtype).Finite := by
    have h1 : (algebraMap (CoordinateRing R) D.carrier).Finite :=
      RingHom.finite_algebraMap.mpr inferInstance
    exact RingHom.Finite.of_comp_finite
      (f := (algebraMap (CoordinateRing R) D.carrier).codRestrict S h0) h1
  have haff {T : Type} [CommRing T] (f g : D.carrier →+* T)
      (hfg : f.comp S.subtype = g.comp S.subtype)
      (γ : AffineCoordinateRing (universalCurve R) →+* D.carrier)
      (hb : ∀ a, γ (algebraMap _ _ a) = algebraMap (CoordinateRing R) D.carrier a)
      (hX : γ (affineX _) ∈ S) (hY : γ (affineY _) ∈ S) : f.comp γ = g.comp γ := by
    have hS (s : D.carrier) (hs : s ∈ S) : f s = g s :=
      congrArg (fun k : S →+* T => k ⟨s, hs⟩) hfg
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change f (γ (algebraMap _ _ a)) = g (γ (algebraMap _ _ a))
        rw [hb]
        exact hS _ (h0 a)
      · exact hS _ hX
    · exact hS _ hY
  have hepi : Epi (CommRingCat.ofHom S.subtype) := by
    constructor
    intro T f g hfg
    have hfg' : f.hom.comp S.subtype = g.hom.comp S.subtype := congrArg CommRingCat.Hom.hom hfg
    have hS (s : D.carrier) (hs : s ∈ S) : f.hom s = g.hom s :=
      congrArg (fun k : S →+* T => k ⟨s, hs⟩) hfg'
    apply Spec.map_injective
    apply D.points_ext_of_coefficientMap (T := T)
      (g.hom.comp (algebraMap (CoordinateRing R) D.carrier))
    · rw [D.baseMap_eq_spec, ← Spec.map_comp]
      congr 1
      ext a
      exact hS _ (h0 a)
    · rw [D.baseMap_eq_spec, ← Spec.map_comp]
      rfl
    · rw [← D.firstAffine_spec, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (haff f.hom g.hom hfg' D.firstAffine
        (D.affine_base D.first D.firstAffine_spec) hx1 hy1)
    · rw [← D.secondAffine_spec, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (haff f.hom g.hom hfg' D.secondAffine
        (D.affine_base D.second D.secondAffine_spec) hx2 hy2)
  have hs := RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom S.subtype) hfin
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy⟩ := hs x
  rw [← hy]
  exact y.2

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.subring_eq_top
