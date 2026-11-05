import RequestProject.Reuse.CommGroupSchemeKernelPrimePowerTorsion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Geometry of actual group-morphism kernels and their bounded torsion factors. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]

/-- The actual kernel inclusion is closed when the target group is separated. -/
theorem morphismKernelIncl_isClosedImmersion [IsSeparated H.hom] :
    IsClosedImmersion (morphismKernelIncl G H f) := by
  change IsClosedImmersion (pullback.fst f.left H.one)
  infer_instance

/-- Flatness of the original morphism passes to its actual kernel structure map. -/
theorem morphismKernel_flat [Flat f.left] :
    Flat (morphismKernel G H f).hom := by
  change Flat (pullback.snd f.left H.one)
  infer_instance

/-- Local finite presentation passes to the literal kernel structure map. -/
theorem morphismKernel_locallyOfFinitePresentation [LocallyOfFinitePresentation f.left] :
    LocallyOfFinitePresentation (morphismKernel G H f).hom := by
  change LocallyOfFinitePresentation (pullback.snd f.left H.one)
  infer_instance

section BoundedFactor
variable (h : H.overObj ⟶ G.overObj) [IsMonHom h]
variable (p n : ℕ) (hcomp : f ≫ h = G.mulByNOver (p ^ n))
include h hcomp

/-- The bounded torsion factor is closed; target torsion need not be flat. -/
theorem morphismKernelToPrimePowerTorsion_isClosedImmersion [IsSeparated H.hom] :
    IsClosedImmersion (morphismKernelToPrimePowerTorsion G H f h p n hcomp) := by
  haveI : IsClosedImmersion (morphismKernelIncl G H f) :=
    morphismKernelIncl_isClosedImmersion G H f
  haveI : IsClosedImmersion
      (morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ G.torsionIncl (p ^ n)) := by
    rw [morphismKernelToPrimePowerTorsion_incl]
    infer_instance
  haveI : Mono G.one := mono_of_mono_fac G.one_hom
  haveI : Mono (G.torsionIncl (p ^ n)) := by
    change Mono (pullback.fst (G.mulByN (p ^ n)) G.one)
    infer_instance
  exact IsClosedImmersion.of_comp _ (G.torsionIncl (p ^ n))

/-- Finiteness is derived from finite torsion, without assuming the original map finite. -/
theorem morphismKernel_isFinite_of_finite_primePowerTorsion
    [IsSeparated H.hom] [IsFinite (G.torsion (p ^ n)).hom] :
    IsFinite (morphismKernel G H f).hom := by
  haveI : IsClosedImmersion (morphismKernelToPrimePowerTorsion G H f h p n hcomp) :=
    morphismKernelToPrimePowerTorsion_isClosedImmersion G H f h p n hcomp
  have hf : IsFinite
      (morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ (G.torsion (p ^ n)).hom) :=
    inferInstance
  rw [morphismKernelToPrimePowerTorsion_over] at hf
  exact hf

end BoundedFactor
end VasiuICM.CommGroupSchemeOver
