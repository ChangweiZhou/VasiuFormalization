import RequestProject.Vasiu.OriginalTripleOverlapAlgebra
import RequestProject.Vasiu.GlueTriplePullbackTransport
import Mathlib.AlgebraicGeometry.Pullbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The modeled triple schemes have genuine native pullback witnesses on
the ORIGINAL affine atlas. All arrows are Spec of the literal structural-R
restriction maps; no tensor comparison or Cartesian square is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- Spec of the actual structural-R restriction map. -/
def affineAtlasSpecRestriction (U V : A.carrier.Opens) (hVU : V ≤ U) :
    Spec Γ(A.carrier,V) ⟶ Spec Γ(A.carrier,U) := by
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  exact Spec.map (CommRingCat.ofHom (A.affineAtlasRestriction U V hVU).toRingHom)

@[simp] theorem affineAtlasSpecRestriction_eq (U V : A.carrier.Opens) (hVU : V ≤ U) :
    A.affineAtlasSpecRestriction U V hVU =
      Spec.map (A.carrier.presheaf.map (homOfLE hVU).op) := rfl

/-- The same literal restriction maps compose before any finite descent. -/
theorem affineAtlasSpecRestriction_comp (U V W : A.carrier.Opens)
    (hVU : V ≤ U) (hWV : W ≤ V) :
    A.affineAtlasSpecRestriction V W hWV ≫ A.affineAtlasSpecRestriction U V hVU =
      A.affineAtlasSpecRestriction U W (hWV.trans hVU) := by
  simp only [affineAtlasSpecRestriction_eq, ← Spec.map_comp, ← Functor.map_comp]
  rfl

/-- Native Cartesian witness on the exact triple ring used by the checked
R-algebra tensor presentation. This is the H input of glueTriplePullbackMap. -/
theorem affineAtlasTripleSpec_isPullback (U V W : A.carrier.affineOpens) :
    let UV := U.1 ⊓ V.1
    let UW := U.1 ⊓ W.1
    IsPullback
      (A.affineAtlasSpecRestriction UV (UV ⊓ UW) inf_le_left)
      (A.affineAtlasSpecRestriction UW (UV ⊓ UW) inf_le_right)
      (A.affineAtlasSpecRestriction U.1 UV inf_le_left)
      (A.affineAtlasSpecRestriction U.1 UW inf_le_left) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (affineIntersection_restriction_isPushout U
      ⟨U.1 ⊓ V.1,A.identityDivisor_affine_intersection U V⟩
      ⟨U.1 ⊓ W.1,A.identityDivisor_affine_intersection U W⟩ inf_le_left inf_le_left)

/-- Exact domain conversion from the ORIGINAL triple Spec to the nested
pair pullback expected by native Scheme.GlueData. -/
def affineAtlasTripleSpecPullbackIso (U V W : A.carrier.affineOpens) :
    Spec Γ(A.carrier,A.affineAtlasTripleOpen U.1 V.1 W.1) ≅
      pullback
        (A.affineAtlasSpecRestriction U.1 (U.1 ⊓ V.1) inf_le_left)
        (A.affineAtlasSpecRestriction U.1 (U.1 ⊓ W.1) inf_le_left) :=
  (A.affineAtlasTripleSpec_isPullback U V W).isoPullback

@[reassoc] theorem affineAtlasTripleSpecPullbackIso_fst (U V W : A.carrier.affineOpens) :
    (A.affineAtlasTripleSpecPullbackIso U V W).hom ≫ pullback.fst _ _ =
      A.affineAtlasSpecRestriction (U.1 ⊓ V.1)
        (A.affineAtlasTripleOpen U.1 V.1 W.1) inf_le_left :=
  (A.affineAtlasTripleSpec_isPullback U V W).isoPullback_hom_fst

@[reassoc] theorem affineAtlasTripleSpecPullbackIso_snd (U V W : A.carrier.affineOpens) :
    (A.affineAtlasTripleSpecPullbackIso U V W).hom ≫ pullback.snd _ _ =
      A.affineAtlasSpecRestriction (U.1 ⊓ W.1)
        (A.affineAtlasTripleOpen U.1 V.1 W.1) inf_le_right :=
  (A.affineAtlasTripleSpec_isPullback U V W).isoPullback_hom_snd

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleSpec_isPullback
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleSpecPullbackIso
