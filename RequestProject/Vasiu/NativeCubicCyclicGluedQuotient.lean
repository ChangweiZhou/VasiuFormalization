import RequestProject.Vasiu.NativeCubicCyclicQuotientOverlapGround
import RequestProject.Vasiu.TwoOpenChartGluingOver

/-! The literal two local invariant quotients glued along their produced
quotient-image overlap isomorphism. This constructs a scheme over the original
coefficient ring, not yet a descended group or elliptic structure. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicQuotientChartPair : Fin 2 → Scheme :=
  ![nativeCyclicChartQuotient W n hu P Q hn hb 0,
    nativeCyclicChartQuotient W n hu P Q hn hb 1]

def nativeCyclicQuotientGluingArrow (b : Fin 2) :
    (nativeCyclicQuotientOverlap W n hu P Q hn hb 0 1).toScheme ⟶
      nativeCyclicQuotientChartPair W n hu P Q hn hb b := by
  refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun d => Fin.elim0 d) c) b
  · exact nativeCyclicQuotientOverlapLeft W n hu P Q hn hb 0 1
  · exact nativeCyclicQuotientOverlapRight W n hu P Q hn hb 0 1

instance nativeCyclicQuotientGluingArrow_isOpenImmersion (b : Fin 2) :
    IsOpenImmersion (nativeCyclicQuotientGluingArrow W n hu P Q hn hb b) := by
  fin_cases b
  · change IsOpenImmersion (nativeCyclicQuotientOverlapLeft W n hu P Q hn hb 0 1)
    infer_instance
  · change IsOpenImmersion (nativeCyclicQuotientOverlapRight W n hu P Q hn hb 0 1)
    infer_instance

def nativeCyclicGluedQuotient : Scheme :=
  twoOpenChartGlue (nativeCyclicQuotientGluingArrow W n hu P Q hn hb)

def nativeCyclicGluedQuotientInclusion (b : Fin 2) :
    nativeCyclicQuotientChartPair W n hu P Q hn hb b ⟶
      nativeCyclicGluedQuotient W n hu P Q hn hb :=
  twoOpenChartInclusion (nativeCyclicQuotientGluingArrow W n hu P Q hn hb) b

instance nativeCyclicGluedQuotientInclusion_isOpenImmersion (b : Fin 2) :
    IsOpenImmersion (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b) := by
  unfold nativeCyclicGluedQuotientInclusion
  infer_instance

def nativeCyclicQuotientChartPairStructure (b : Fin 2) :
    nativeCyclicQuotientChartPair W n hu P Q hn hb b ⟶ Spec (.of R) := by
  refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun d => Fin.elim0 d) c) b
  · exact nativeCyclicChartQuotientStructure W n hu P Q hn hb 0
  · exact nativeCyclicChartQuotientStructure W n hu P Q hn hb 1

theorem nativeCyclicQuotientGluingArrow_over (b : Fin 2) :
    nativeCyclicQuotientGluingArrow W n hu P Q hn hb b ≫
      nativeCyclicQuotientChartPairStructure W n hu P Q hn hb b =
    nativeCyclicQuotientOverlapLeft W n hu P Q hn hb 0 1 ≫
      nativeCyclicChartQuotientStructure W n hu P Q hn hb 0 := by
  fin_cases b
  · rfl
  · exact (nativeCyclicQuotientOverlapEmbeddings_ground W n hu P Q hn hb 0 1).symm

def nativeCyclicGluedQuotientStructure :
    nativeCyclicGluedQuotient W n hu P Q hn hb ⟶ Spec (.of R) :=
  twoOpenChartGroundMap (nativeCyclicQuotientGluingArrow W n hu P Q hn hb)
    (nativeCyclicQuotientOverlapLeft W n hu P Q hn hb 0 1 ≫
      nativeCyclicChartQuotientStructure W n hu P Q hn hb 0)
    (nativeCyclicQuotientChartPairStructure W n hu P Q hn hb)
    (nativeCyclicQuotientGluingArrow_over W n hu P Q hn hb)

@[reassoc] theorem nativeCyclicGluedQuotientInclusion_over (b : Fin 2) :
    nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b ≫
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb =
    nativeCyclicQuotientChartPairStructure W n hu P Q hn hb b :=
  twoOpenChartInclusion_ground _ _ _ _ b

theorem nativeCyclicGluedQuotientInclusion_jointly_surjective
    (x : nativeCyclicGluedQuotient W n hu P Q hn hb) :
    ∃ (b : Fin 2) (y : nativeCyclicQuotientChartPair W n hu P Q hn hb b),
      nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b y = x :=
  twoOpenChartInclusion_jointly_surjective _ x

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientGluingArrow_over
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientInclusion_jointly_surjective
