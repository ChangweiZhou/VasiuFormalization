import RequestProject.Reuse.PowerSeriesLinearQuotient
import RequestProject.Reuse.WittPowerSeriesMaximalComplete
import RequestProject.Reuse.PowerSeriesPrincipalMaximalIdeal

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "A" => PowerSeries (WittVector p k)
local instance wittIteratedOuterCoefficientAlgebra : Algebra A (PowerSeries A) :=
  MvPowerSeries.instAlgebra

theorem witt_powerSeries_p_mem_maximal : (p : A) ∈ maximalIdeal A := by
  have hr : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq
  have hm := powerSeries_maximalIdeal_span_pair (WittVector p k) p hr
  have hmem : PowerSeries.C (p : WittVector p k) ∈ maximalIdeal A :=
    Eq.mpr (congrArg (fun I : Ideal A => PowerSeries.C (p : WittVector p k) ∈ I) hm)
      (Ideal.subset_span (Set.mem_insert _ _))
  simpa only [map_natCast] using! hmem

def wittIteratedLinearQuotientEquiv :
    (PowerSeries A ⧸ Ideal.span {((Polynomial.X - Polynomial.C (p : A) : Polynomial A) : PowerSeries A)}) ≃ₐ[A] A := by
  letI := witt_powerSeries_maximalIdeal_complete p k
  exact powerSeriesLinearQuotientEquiv (maximalIdeal A) (p : A) (witt_powerSeries_p_mem_maximal p k)

theorem wittIteratedLinearQuotientEquiv_polynomial (P : Polynomial A) :
    wittIteratedLinearQuotientEquiv p k (Ideal.Quotient.mk _ (P : PowerSeries A)) = P.eval (p : A) := by
  letI := witt_powerSeries_maximalIdeal_complete p k
  exact powerSeriesLinearQuotientEquiv_polynomial (maximalIdeal A) (p : A)
    (witt_powerSeries_p_mem_maximal p k) P

end VasiuICM
