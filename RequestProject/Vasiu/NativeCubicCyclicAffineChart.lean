import RequestProject.Vasiu.NativeCubicCyclicTwoAffineCover
import RequestProject.Vasiu.IntrinsicBasisCyclicAffineOverAction
import RequestProject.Vasiu.IntrinsicBasisCyclicAffineGraphs

/-! Universe-0 specialization for the original arithmetic universal-family tower.
The independently proved universe-general cover/action/graph results are unchanged.

Named actual cyclic-complement chart and its original-base action.
All geometric instances are produced from the native elliptic cubic. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
local instance chartSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
local instance chartSmoothDimension :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

def nativeCyclicChartOpen (b : ZMod n) : (projectiveScheme W).Opens := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  exact (projectiveCommGroupScheme W).cyclicCosetComplement n P Q b

def nativeCyclicChartStructure (b : ZMod n) :
    (nativeCyclicChartOpen W n hu P Q b).toScheme ⟶ Spec (.of R) :=
  (nativeCyclicChartOpen W n hu P Q b).ι ≫ structureMorphism W

instance nativeCyclicChart_isAffine (b : ZMod n) :
    IsAffine (nativeCyclicChartOpen W n hu P Q b).toScheme := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  exact cyclicCosetComplement_isAffine W n P Q b

instance nativeCyclicChartStructure_locallyOfFinitePresentation (b : ZMod n) :
    LocallyOfFinitePresentation (nativeCyclicChartStructure W n hu P Q b) := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : SmoothOfRelativeDimension 1 (structureMorphism W) :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Smooth (structureMorphism W) := SmoothOfRelativeDimension.smooth (n := 1) _
  unfold nativeCyclicChartStructure
  infer_instance

variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicChartAction (b : ZMod n) : Multiplicative (ZMod n) →*
    Aut (Over.mk (nativeCyclicChartStructure W n hu P Q b)) := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationOverAction n P Q h.1 h.2 b

def nativeCyclicChartGraph (b : ZMod n) (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartOpen W n hu P Q b).toScheme ⟶
      pullback (nativeCyclicChartStructure W n hu P Q b)
        (nativeCyclicChartStructure W n hu P Q b) := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationGraph n P Q h.1 h.2 b c.toAdd

@[reassoc] theorem nativeCyclicChartGraph_fst (b : ZMod n) (c : Multiplicative (ZMod n)) :
    nativeCyclicChartGraph W n hu P Q hn hb b c ≫ pullback.fst _ _ = 𝟙 _ := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationGraph_fst n P Q _ _ b c.toAdd

@[reassoc] theorem nativeCyclicChartGraph_snd (b : ZMod n) (c : Multiplicative (ZMod n)) :
    nativeCyclicChartGraph W n hu P Q hn hb b c ≫ pullback.snd _ _ =
      (nativeCyclicChartAction W n hu P Q hn hb b c).asIso.hom.left := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationGraph_snd n P Q _ _ b c.toAdd

theorem nativeCyclicChartGraphs_disjoint (b : ZMod n) :
    Pairwise fun c d : Multiplicative (ZMod n) =>
      Disjoint (Set.range (nativeCyclicChartGraph W n hu P Q hn hb b c))
        (Set.range (nativeCyclicChartGraph W n hu P Q hn hb b d)) := by
  letI : Etale ((projectiveCommGroupScheme W).torsion n).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  let h := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  intro c d hcd
  exact (projectiveCommGroupScheme W).cyclicCosetTranslationGraph_pairwise_disjoint
    n P Q h.1 h.2 b hb (fun he => hcd (congrArg Multiplicative.ofAdd he))

#print axioms nativeCyclicChartAction
#print axioms nativeCyclicChartGraphs_disjoint
end VasiuICM.WeierstrassCubic
