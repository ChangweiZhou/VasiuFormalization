import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientGraphIso
import RequestProject.Vasiu.SeparatedQuotientOfFiniteGraphIso

/-! Separatedness of the SAME actual glued cyclic quotient over the original
coefficient ring. Its finite graph decomposition and covering projection are
produced, not new hypotheses. No smoothness or target group is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_isSeparated :
    IsSeparated (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  let q := nativeCyclicGluedQuotientProjection W n hu P Q hn hb
  let r := nativeCyclicGluedQuotientStructure W n hu P Q hn hb
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI : IsFinite q := hq.1
  letI : Etale q := hq.2.1
  letI : Surjective q := hq.2.2
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (q ≫ r) := by
    change IsSeparated (nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    rw [nativeCyclicGluedQuotientProjection_over]
    infer_instance
  letI : IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
    nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb
  exact isSeparated_of_finite_graph_iso q r
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_isSeparated
