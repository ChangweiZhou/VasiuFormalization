import RequestProject.Vasiu.NativeCubicCyclicSchemeKernel
import RequestProject.Vasiu.FiniteGraphQuotientConstantFinrank
import Mathlib.Algebra.Group.TypeTags.Finite

/-! The literal native cyclic quotient projection has finite-flat scheme
rank n at EVERY target point. This is derived from actual fibre-scheme
trivializations, not a count of kernel sections or an assumed isogeny degree. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicQuotientProjection_finrank
    (y : nativeCyclicGluedQuotient W n hu P Q hn hb) :
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb).finrank y = n := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI := hq.1
  letI := hq.2.1
  letI := hq.2.2
  letI := nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb
  have hr := finiteGraphQuotient_finrank
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb) y
  simpa only [Fintype.card_multiplicative,ZMod.card] using! hr

theorem nativeCyclicQuotientProjection_finrank_eq_const :
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb).finrank = fun _ => n := by
  funext y
  exact nativeCyclicQuotientProjection_finrank W n hu P Q hn hb y

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientProjection_finrank
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientProjection_finrank_eq_const
