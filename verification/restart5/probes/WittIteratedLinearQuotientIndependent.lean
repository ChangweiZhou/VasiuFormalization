import RequestProject.Reuse.WittIteratedLinearQuotient
#check VasiuICM.witt_powerSeries_p_mem_maximal
#print axioms VasiuICM.witt_powerSeries_p_mem_maximal
#check VasiuICM.wittIteratedLinearQuotientEquiv
#print axioms VasiuICM.wittIteratedLinearQuotientEquiv
#check VasiuICM.wittIteratedLinearQuotientEquiv_polynomial
#print axioms VasiuICM.wittIteratedLinearQuotientEquiv_polynomial
example (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (a : PowerSeries (WittVector p k)) :
    letI : Algebra (PowerSeries (WittVector p k)) (PowerSeries (PowerSeries (WittVector p k))) :=
      PowerSeries.instAlgebra
    algebraMap (PowerSeries (WittVector p k)) (PowerSeries (PowerSeries (WittVector p k))) a =
      PowerSeries.C a := by rfl
