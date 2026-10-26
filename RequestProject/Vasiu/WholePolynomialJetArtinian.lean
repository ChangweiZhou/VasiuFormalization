import RequestProject.Vasiu.WholeAlgebraQuotientTrace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module

/-! Whole finite-free polynomial-algebra jets are Artinian, without reduction
or selection of a branch. This supplies the actual ring to the selected
idempotent producer; every nilpotent and complementary branch is retained. -/
noncomputable section
open scoped Polynomial
namespace VasiuICM
variable (K B : Type*) [Field K] [CommRing B] [Algebra K[X] B]
    [Module.Free K[X] B] [Module.Finite K[X] B]

theorem wholePolynomialMonicQuotient_isArtinian (p : K[X]) (hp : p.Monic) :
    IsArtinianRing (B ⧸ (Ideal.span {p}).map (algebraMap K[X] B)) := by
  letI : Module.Finite K (K[X] ⧸ Ideal.span {p}) := hp.finite_quotient
  letI : IsArtinianRing (K[X] ⧸ Ideal.span {p}) :=
    IsArtinianRing.of_finite K _
  letI : Module.Finite (K[X] ⧸ Ideal.span {p})
      (B ⧸ (Ideal.span {p}).map (algebraMap K[X] B)) :=
    (quotientAlgebra_finite_free K[X] B (Ideal.span {p})).1
  exact IsArtinianRing.of_finite (K[X] ⧸ Ideal.span {p}) _

theorem wholePolynomialJet_isArtinian (N : ℕ) :
    IsArtinianRing (B ⧸ (Ideal.span {(Polynomial.X : K[X]) ^ (N+1)}).map
      (algebraMap K[X] B)) :=
  wholePolynomialMonicQuotient_isArtinian K B _ (Polynomial.monic_X.pow (N+1))
end VasiuICM
#print axioms VasiuICM.wholePolynomialJet_isArtinian
