import RequestProject.Vasiu.EtaleAlgebraReduced
import Mathlib.RingTheory.RingHom.StandardSmooth

/-! # Reducedness from a standard-smooth presentation

A standard-smooth algebra over a domain is étale over a polynomial ring
over that domain, and is therefore reduced. This is a genuine local
algebraic consequence, independent of any genus or global section theorem.
-/

noncomputable section
universe u v

namespace VasiuICM

/-- Standard-smooth algebras over domains are reduced. -/
theorem standardSmooth_isReduced_of_isDomain
    {R : Type u} {E : Type v} [CommRing R] [IsDomain R] [CommRing E]
    (f : R →+* E) (hf : f.IsStandardSmooth) : IsReduced E := by
  obtain ⟨n, g, _, hg⟩ := hf.exists_etale_mvPolynomial
  letI := g.toAlgebra
  letI : Algebra.Etale (MvPolynomial (Fin n) R) E := hg.toAlgebra
  exact etaleAlgebra_isReduced_of_isDomain (MvPolynomial (Fin n) R) E

end VasiuICM

#print axioms VasiuICM.standardSmooth_isReduced_of_isDomain
