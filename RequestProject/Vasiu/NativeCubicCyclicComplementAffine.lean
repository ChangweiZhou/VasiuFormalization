import RequestProject.Vasiu.NativeCubicTranslatedAffineOpen
import RequestProject.Vasiu.IntrinsicBasisCyclicOrbitComplements
import RequestProject.Vasiu.SeparatedAffineOpenIntersection

/-! Actual finite cyclic-coset complements are affine on the same native cubic. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM

theorem isAffineOpen_finsetInf_over_affine {X S : Scheme.{u}}
    (f : X ⟶ S) [IsAffine S] [IsSeparated f]
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.inf_singleton] using! hU i
  | cons i s hi hs ih =>
      rw [Finset.inf_cons]
      exact isAffineOpen_inf_over_affine f (hU i) ih

namespace WeierstrassCubic
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable [IsSeparated (projectiveCommGroupScheme W).hom]
variable [SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom]
variable (n : ℕ) [NeZero n] [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
  (projectiveCommGroupScheme W).hom)

theorem cyclicCosetComplement_isAffine (b : ZMod n) :
    IsAffineOpen ((projectiveCommGroupScheme W).cyclicCosetComplement n P Q b) := by
  classical
  let G := projectiveCommGroupScheme W
  let V : ZMod n → (projectiveScheme W).Opens := fun a =>
    sectionComplementAffineOpen W
      ⟨G.cyclicCosetSection n P Q b a, G.cyclicCosetSection_over n P Q b a⟩
  have hV : ∀ a, IsAffineOpen (V a) := fun a => sectionComplementAffineOpen_isAffine W _
  have he : (Finset.univ.inf V) = G.cyclicCosetComplement n P Q b := by
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    ext x
    simp [V, sectionComplementAffineOpen_mem,
      CommGroupSchemeOver.cyclicCosetComplement, CommGroupSchemeOver.cyclicCosetRange]
    rfl
  rw [← he]
  exact isAffineOpen_finsetInf_over_affine G.hom V hV Finset.univ
    ⟨0, Finset.mem_univ _⟩

#print axioms cyclicCosetComplement_isAffine
end WeierstrassCubic
end VasiuICM
