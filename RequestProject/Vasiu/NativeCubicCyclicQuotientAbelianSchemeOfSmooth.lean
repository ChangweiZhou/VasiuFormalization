import RequestProject.Vasiu.NativeCubicCyclicQuotientRelativeDimension
import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Vasiu.NativeCubicCyclicQuotientGeometricConnectedness
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientUniversallyClosed
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientSeparated
import RequestProject.Crystalline.AbelianSchemeCore

/-! Conditional final packaging of the SAME native cyclic quotient.
Smoothness of its literal structure morphism remains explicit. All other
geometry is produced: properness needs no Noetherian assumption because
smoothness gives local finite type, and universal closedness and separatedness
were proved independently. This is not a smoothness-descent theorem. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

variable [Smooth (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)]


theorem nativeCyclicGluedQuotientStructure_isProper_of_smooth :
    IsProper (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  letI := nativeCyclicGluedQuotientStructure_universallyClosed W n hu P Q hn hb
  letI := nativeCyclicGluedQuotientStructure_isSeparated W n hu P Q hn hb
  exact {}

def nativeCyclicQuotientAbelianSchemeOfSmooth :
    AbelianSchemeCore (Spec (.of R)) where
  toCommGroupSchemeOver := nativeCyclicQuotientCommGroup W n hu P Q hn hb
  smooth_hom := by
    change Smooth (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    infer_instance
  isProper_hom := nativeCyclicGluedQuotientStructure_isProper_of_smooth W n hu P Q hn hb
  connected_fibres := by
    intro K _ _ s
    exact nativeCyclicGluedQuotientStructure_geometricallyConnected W n hu P Q hn hb
      s (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)

@[simp] theorem nativeCyclicQuotientAbelianSchemeOfSmooth_group :
    (nativeCyclicQuotientAbelianSchemeOfSmooth W n hu P Q hn hb).toCommGroupSchemeOver =
      nativeCyclicQuotientCommGroup W n hu P Q hn hb := rfl

@[simp] theorem nativeCyclicQuotientAbelianSchemeOfSmooth_hom :
    (nativeCyclicQuotientAbelianSchemeOfSmooth W n hu P Q hn hb).hom =
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb := rfl

theorem nativeCyclicQuotientAbelianSchemeOfSmooth_relativeDimension :
    SmoothOfRelativeDimension 1
      (nativeCyclicQuotientAbelianSchemeOfSmooth W n hu P Q hn hb).hom :=
  nativeCyclicGluedQuotientStructure_relativeDimension_of_smooth W n hu P Q hn hb

#print axioms nativeCyclicGluedQuotientStructure_isProper_of_smooth
#print axioms nativeCyclicQuotientAbelianSchemeOfSmooth
#print axioms nativeCyclicQuotientAbelianSchemeOfSmooth_relativeDimension
end VasiuICM.WeierstrassCubic
