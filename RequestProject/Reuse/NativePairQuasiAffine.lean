import RequestProject.Reuse.NativePairPreimageCover
import Mathlib.AlgebraicGeometry.QuasiAffine
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM

theorem pairOpen_quasiAffine (A : CommRingCat.{u}) (x y : A) :
    (pairOpen A x y).toScheme.IsQuasiAffine := by
  letI : CompactSpace (pairOpen A x y).toScheme :=
    isCompact_iff_compactSpace.mp ((PrimeSpectrum.isCompact_basicOpen x).union
      (PrimeSpectrum.isCompact_basicOpen y))
  exact Scheme.IsQuasiAffine.of_isImmersion (pairOpen A x y).ι

theorem finitePairSource_quasiAffine (A : CommRingCat.{u}) (x y : A)
    {D : Scheme.{u}} (g : D ⟶ (pairOpen A x y).toScheme) [IsFinite g] : D.IsQuasiAffine := by
  letI := pairOpen_quasiAffine A x y
  exact Scheme.IsQuasiAffine.of_isAffineHom g
end VasiuICM
#print axioms VasiuICM.pairOpen_quasiAffine
#print axioms VasiuICM.finitePairSource_quasiAffine
