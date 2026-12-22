import RequestProject.Vasiu.NativeCubicCyclicOverlapDescent
import RequestProject.Vasiu.NativeCubicCyclicOverlapEquivariance
import RequestProject.Vasiu.UniqueInvariantDescentComparison

/-! The two actual quotient-image overlap opens are canonically isomorphic
by their proved invariant descent properties and the native source overlap
swap. No overlap identification or quotient universal property is assumed.
Universe 0, as in the actual invariant quotient construction. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicQuotientOverlap_exists_iso (b d : ZMod n) :
    ∃ E : (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ≅
        (nativeCyclicQuotientOverlap W n hu P Q hn hb d b).toScheme,
      nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫ E.hom =
        (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
          nativeCyclicOverlapProjection W n hu P Q hn hb d b ∧
      nativeCyclicOverlapProjection W n hu P Q hn hb d b ≫ E.inv =
        (nativeCyclicOverlapSwap W n hu P Q b d).inv ≫
          nativeCyclicOverlapProjection W n hu P Q hn hb b d := by
  exact uniqueInvariantDescentComparison_exists_iso
    (nativeCyclicOverlapSwap W n hu P Q b d)
    (nativeCyclicOverlapProjection W n hu P Q hn hb b d)
    (nativeCyclicOverlapProjection W n hu P Q hn hb d b)
    (nativeCyclicOverlapActionMap W n hu P Q hn hb b d)
    (nativeCyclicOverlapActionMap W n hu P Q hn hb d b)
    (nativeCyclicOverlapProjection_invariant W n hu P Q hn hb b d)
    (nativeCyclicOverlapProjection_invariant W n hu P Q hn hb d b)
    (nativeCyclicOverlapSwap_equivariant W n hu P Q hn hb b d)
    (fun f hf => nativeCyclicOverlapProjection_descent W n hu P Q hn hb b d f hf)
    (fun f hf => nativeCyclicOverlapProjection_descent W n hu P Q hn hb d b f hf)

def nativeCyclicQuotientOverlapIso (b d : ZMod n) :
    (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ≅
      (nativeCyclicQuotientOverlap W n hu P Q hn hb d b).toScheme :=
  Classical.choose (nativeCyclicQuotientOverlap_exists_iso W n hu P Q hn hb b d)

@[reassoc] theorem nativeCyclicQuotientOverlapIso_hom (b d : ZMod n) :
    nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫
      (nativeCyclicQuotientOverlapIso W n hu P Q hn hb b d).hom =
    (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
      nativeCyclicOverlapProjection W n hu P Q hn hb d b :=
  (Classical.choose_spec (nativeCyclicQuotientOverlap_exists_iso W n hu P Q hn hb b d)).1

@[reassoc] theorem nativeCyclicQuotientOverlapIso_inv (b d : ZMod n) :
    nativeCyclicOverlapProjection W n hu P Q hn hb d b ≫
      (nativeCyclicQuotientOverlapIso W n hu P Q hn hb b d).inv =
    (nativeCyclicOverlapSwap W n hu P Q b d).inv ≫
      nativeCyclicOverlapProjection W n hu P Q hn hb b d :=
  (Classical.choose_spec (nativeCyclicQuotientOverlap_exists_iso W n hu P Q hn hb b d)).2

#print axioms nativeCyclicQuotientOverlap_exists_iso
#print axioms nativeCyclicQuotientOverlapIso_hom
#print axioms nativeCyclicQuotientOverlapIso_inv
end VasiuICM.WeierstrassCubic
