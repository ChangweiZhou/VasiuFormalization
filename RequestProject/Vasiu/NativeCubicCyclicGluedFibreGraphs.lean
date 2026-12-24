import RequestProject.Vasiu.NativeCubicCyclicGluedNativeCharts
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionInvariance
import RequestProject.Vasiu.OpenChartFibreProductCover
import RequestProject.Vasiu.AffineAutInvariantQuotientGraphIso

/-! Literal inverse-labelled graphs of the actual global quotient and their
original native local graph comparisons. No global fibre relation is assumed. -/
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

def nativeCyclicGluedQuotientGraph (c : Multiplicative (ZMod n)) :
    projectiveScheme W ⟶ pullback (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  pullback.lift (𝟙 _) (nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹)
    (by rw [Category.id_comp, nativeCyclicGluedQuotientProjection_invariant])

@[reassoc] theorem nativeCyclicGluedQuotientGraph_fst (c : Multiplicative (ZMod n)) :
    nativeCyclicGluedQuotientGraph W n hu P Q hn hb c ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem nativeCyclicGluedQuotientGraph_snd (c : Multiplicative (ZMod n)) :
    nativeCyclicGluedQuotientGraph W n hu P Q hn hb c ≫ pullback.snd _ _ =
      nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹ := pullback.lift_snd _ _ _

def nativeCyclicLocalFibreGraph (b : Fin 2) (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).toScheme ⟶
      pullback (nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n))
        (nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n)) :=
  affineAutInvariantQuotientGraph (nativeCyclicChartStructure W n hu P Q (b.val : ZMod n))
    (nativeCyclicChartAction W n hu P Q hn hb (b.val : ZMod n)) c

@[reassoc] theorem nativeCyclicLocalFibreGraph_fst (b : Fin 2) (c : Multiplicative (ZMod n)) :
    nativeCyclicLocalFibreGraph W n hu P Q hn hb b c ≫ pullback.fst _ _ = 𝟙 _ :=
  affineAutInvariantQuotientGraph_fst _ _ _

@[reassoc] theorem nativeCyclicLocalFibreGraph_snd (b : Fin 2) (c : Multiplicative (ZMod n)) :
    nativeCyclicLocalFibreGraph W n hu P Q hn hb b c ≫ pullback.snd _ _ =
      (nativeCyclicChartAction W n hu P Q hn hb (b.val : ZMod n) c⁻¹).asIso.hom.left :=
  affineAutInvariantQuotientGraph_snd _ _ _

theorem nativeCyclicLocalFibreGraphs_isIso (b : Fin 2) :
    IsIso (Sigma.desc (nativeCyclicLocalFibreGraph W n hu P Q hn hb b)) :=
  affineAutInvariantQuotientGraphs_isIso
    (nativeCyclicChartStructure W n hu P Q (b.val : ZMod n))
    (nativeCyclicChartAction W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicChartGraph W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicChartGraph_fst W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicChartGraph_snd W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicChartGraphs_disjoint W n hu P Q hn hb (b.val : ZMod n))

#print axioms nativeCyclicGluedQuotientGraph_fst
#print axioms nativeCyclicGluedQuotientGraph_snd
#print axioms nativeCyclicLocalFibreGraphs_isIso
end VasiuICM.WeierstrassCubic
