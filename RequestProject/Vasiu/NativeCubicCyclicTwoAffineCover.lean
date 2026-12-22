import RequestProject.Vasiu.NativeCubicCyclicComplementAffine
import RequestProject.Vasiu.IntrinsicBasisCyclicComplementStable
import RequestProject.Vasiu.NativeGoodReductionTorsionFiniteEtale

/-! Two actual translation-stable affine opens on the same native elliptic
cubic, omitting the first cyclic orbit and its second-generator coset.
Only ellipticity, invertibility of n, n ≥ 2 and the original full basis occur.
No quotient, isogeny, short equation or invertibility of 2 or 3 is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
local instance cyclicCoverSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
local instance cyclicCoverSmoothDimension :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W

theorem nativeCubic_cyclic_twoAffineCover (n : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hu : IsUnit (n : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q) :
    letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
      (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
    ∃ (hP : (schemeHomOverToOverHom P)^n=1)
      (hQ : (schemeHomOverToOverHom Q)^n=1),
    IsAffineOpen ((projectiveCommGroupScheme W).cyclicCosetComplement n P Q 0) ∧
    IsAffineOpen ((projectiveCommGroupScheme W).cyclicCosetComplement n P Q 1) ∧
    (projectiveCommGroupScheme W).cyclicCosetComplement n P Q 0 ⊔
      (projectiveCommGroupScheme W).cyclicCosetComplement n P Q 1 = ⊤ ∧
    ∀ b c : ZMod n,
      ((projectiveCommGroupScheme W).cyclicBasisTranslation n P Q hP hQ c).hom ⁻¹ᵁ
        (projectiveCommGroupScheme W).cyclicCosetComplement n P Q b =
          (projectiveCommGroupScheme W).cyclicCosetComplement n P Q b := by
  let G := projectiveCommGroupScheme W
  letI : Etale (G.torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  obtain ⟨hP,hQ⟩ := hb.generators_pow_eq_one G (𝟙 _) hn
  refine ⟨hP,hQ,cyclicCosetComplement_isAffine W n P Q 0,
    cyclicCosetComplement_isAffine W n P Q 1,
    G.cyclicCosetComplements_cover n P Q hb hn, ?_⟩
  exact G.cyclicCosetComplement_translation_stable n P Q hP hQ

#print axioms nativeCubic_cyclic_twoAffineCover
end VasiuICM.WeierstrassCubic
