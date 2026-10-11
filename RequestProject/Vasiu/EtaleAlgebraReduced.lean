import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Localization.FractionRing

/-! # Reducedness of étale algebras over domains

Flatness injects an étale algebra over a domain into its fraction-field
base change. The latter is reduced by the unramified-over-field theorem.
This is an algebraic prerequisite for deriving reducedness of the original
smooth field fibres; it makes no global section or Riemann-Roch claim.
-/

noncomputable section
universe u v
open scoped TensorProduct

namespace VasiuICM

/-- Étale algebras over domains are reduced, with no integrality hypothesis
on the étale algebra itself. -/
theorem etaleAlgebra_isReduced_of_isDomain
    (R : Type u) (E : Type v) [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] [Algebra.Etale R E] : IsReduced E := by
  let K := FractionRing R
  letI : IsReduced (K ⊗[R] E) :=
    Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] E)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : E →ₐ[R] K ⊗[R] E)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

end VasiuICM

#print axioms VasiuICM.etaleAlgebra_isReduced_of_isDomain
