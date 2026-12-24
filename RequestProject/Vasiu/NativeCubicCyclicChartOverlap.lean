import RequestProject.Vasiu.NativeCubicCyclicAffineChart

/-! Universe-0 actual affine overlaps of the original cyclic-complement charts.
Their restricted cyclic actions preserve these literal open subsets. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

def nativeCyclicChartOverlap (b d : ZMod n) :
    (nativeCyclicChartOpen W n hu P Q b).toScheme.Opens :=
  (nativeCyclicChartOpen W n hu P Q b).ι ⁻¹ᵁ nativeCyclicChartOpen W n hu P Q d

instance nativeCyclicChartOverlap_isAffine (b d : ZMod n) :
    IsAffine (nativeCyclicChartOverlap W n hu P Q b d).toScheme := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (structureMorphism W) := inferInstance
  letI : IsAffineHom ((nativeCyclicChartOpen W n hu P Q b).ι ≫ structureMorphism W) :=
    inferInstance
  letI : IsAffineHom (nativeCyclicChartOpen W n hu P Q b).ι :=
    IsAffineHom.of_comp _ (structureMorphism W)
  exact (show IsAffineOpen (nativeCyclicChartOpen W n hu P Q d) from nativeCyclicChart_isAffine W n hu P Q d).preimage _

theorem nativeCyclicChartOverlap_stable (hn : 2 ≤ n)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
    (b d : ZMod n) (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartAction W n hu P Q hn hb b c).asIso.hom.left ⁻¹ᵁ
      nativeCyclicChartOverlap W n hu P Q b d = nativeCyclicChartOverlap W n hu P Q b d := by
  let G := projectiveCommGroupScheme W
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated G.hom := inferInstanceAs (IsSeparated (structureMorphism W))
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Etale (G.torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one G (𝟙 _) hn
  change (G.cyclicCosetTranslationMap n P Q h.1 h.2 b c.toAdd) ⁻¹ᵁ
      ((G.cyclicCosetComplement n P Q b).ι ⁻¹ᵁ G.cyclicCosetComplement n P Q d) =
    (G.cyclicCosetComplement n P Q b).ι ⁻¹ᵁ G.cyclicCosetComplement n P Q d
  rw [← Scheme.Hom.comp_preimage, G.cyclicCosetTranslationMap_ι,
    Scheme.Hom.comp_preimage, G.cyclicCosetComplement_translation_stable]

#print axioms nativeCyclicChartOverlap_isAffine
#print axioms nativeCyclicChartOverlap_stable
end VasiuICM.WeierstrassCubic
