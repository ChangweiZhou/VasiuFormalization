import RequestProject.Vasiu.NativeCubicCyclicOverlapRestriction
import RequestProject.Vasiu.NativeOpenOverlapSwap

/-! The canonical actual overlap swap intertwines the SAME native cyclic
actions. No overlap or action isomorphism is supplied. Universe 0. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
local instance overlapSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
local instance overlapSmoothDimension :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicAmbientTranslation (c : Multiplicative (ZMod n)) :
    projectiveScheme W ⟶ projectiveScheme W := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact ((projectiveCommGroupScheme W).cyclicBasisTranslation n P Q h.1 h.2 c.toAdd).hom

@[reassoc] theorem nativeCyclicChartAction_ambient (b : ZMod n)
    (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartAction W n hu P Q hn hb b c).asIso.hom.left ≫
      (nativeCyclicChartOpen W n hu P Q b).ι =
    (nativeCyclicChartOpen W n hu P Q b).ι ≫
      nativeCyclicAmbientTranslation W n P Q hn hb c := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationMap_ι n P Q h.1 h.2 b c.toAdd

@[reassoc] theorem nativeCyclicOverlapAction_ambient (b d : ZMod n)
    (c : Multiplicative (ZMod n)) :
    nativeCyclicOverlapActionMap W n hu P Q hn hb b d c ≫
      (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
        (nativeCyclicChartOpen W n hu P Q b).ι =
    (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      (nativeCyclicChartOpen W n hu P Q b).ι ≫
        nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹ := by
  rw [nativeCyclicOverlapActionMap_ι_assoc, nativeCyclicChartAction_ambient]

def nativeCyclicOverlapSwap (b d : ZMod n) :
    (nativeCyclicChartOverlap W n hu P Q b d).toScheme ≅
      (nativeCyclicChartOverlap W n hu P Q d b).toScheme :=
  nativeOpenOverlapSwap (projectiveScheme W)
    (nativeCyclicChartOpen W n hu P Q b) (nativeCyclicChartOpen W n hu P Q d)

@[reassoc] theorem nativeCyclicOverlapSwap_over (b d : ZMod n) :
    (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
      (nativeCyclicChartOverlap W n hu P Q d b).ι ≫
        (nativeCyclicChartOpen W n hu P Q d).ι =
    (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      (nativeCyclicChartOpen W n hu P Q b).ι := nativeOpenOverlapSwap_over _ _ _

theorem nativeCyclicOverlapSwap_equivariant (b d : ZMod n)
    (c : Multiplicative (ZMod n)) :
    nativeCyclicOverlapActionMap W n hu P Q hn hb b d c ≫
      (nativeCyclicOverlapSwap W n hu P Q b d).hom =
    (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
      nativeCyclicOverlapActionMap W n hu P Q hn hb d b c :=
  nativeOpenOverlapSwap_commutes _ _ _
    (nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹) _ _
    (nativeCyclicOverlapAction_ambient W n hu P Q hn hb b d c)
    (nativeCyclicOverlapAction_ambient W n hu P Q hn hb d b c)

#print axioms nativeCyclicOverlapSwap_over
#print axioms nativeCyclicOverlapSwap_equivariant
end VasiuICM.WeierstrassCubic
