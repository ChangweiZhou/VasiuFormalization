import RequestProject.Reuse.CommGroupSchemeKernel

/-! A bounded-denominator identity factors an actual morphism kernel through torsion. -/
noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]
variable (h : H.overObj ⟶ G.overObj) [IsMonHom h]
variable (p n : ℕ) (hcomp : f ≫ h = G.mulByNOver (p ^ n))
include h hcomp

/-- The actual kernel inclusion is killed by the prescribed multiplier. -/
theorem morphismKernelIncl_comp_primePower :
    morphismKernelIncl G H f ≫ G.mulByN (p ^ n) =
      morphismKernelStruct G H f ≫ G.one := by
  have hf : f.left ≫ h.left = G.mulByN (p ^ n) :=
    congrArg (fun q => q.left) hcomp
  have he : H.one ≫ h.left = G.one :=
    congrArg (fun q => q.left) (IsMonHom.one_hom h)
  rw [← hf, ← Category.assoc, morphismKernelIncl_comp_map, Category.assoc, he]

/-- The canonical map into the actual torsion pullback. -/
def morphismKernelToPrimePowerTorsion :
    morphismKernelCarrier G H f ⟶ (G.torsion (p ^ n)).carrier :=
  pullback.lift (morphismKernelIncl G H f) (morphismKernelStruct G H f)
    (morphismKernelIncl_comp_primePower G H f h p n hcomp)

@[reassoc (attr := simp)] theorem morphismKernelToPrimePowerTorsion_incl :
    morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ G.torsionIncl (p ^ n) =
      morphismKernelIncl G H f := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem morphismKernelToPrimePowerTorsion_over :
    morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ (G.torsion (p ^ n)).hom =
      morphismKernelStruct G H f := pullback.lift_snd _ _ _

/-- Inclusion readback alone determines the factor map. -/
theorem morphismKernelToPrimePowerTorsion_unique
    (a : morphismKernelCarrier G H f ⟶ (G.torsion (p ^ n)).carrier)
    (ha : a ≫ G.torsionIncl (p ^ n) = morphismKernelIncl G H f) :
    a = morphismKernelToPrimePowerTorsion G H f h p n hcomp := by
  have hb : a ≫ G.torsionStruct (p ^ n) = morphismKernelStruct G H f := by
    calc
      a ≫ G.torsionStruct (p ^ n) = a ≫ G.torsionIncl (p ^ n) ≫ G.hom := by
        rw [G.torsionIncl_comp_hom]
      _ = morphismKernelIncl G H f ≫ G.hom := by rw [← Category.assoc, ha]
      _ = morphismKernelStruct G H f := morphismKernelIncl_comp_hom G H f
  apply pullback.hom_ext
  · exact ha.trans (morphismKernelToPrimePowerTorsion_incl G H f h p n hcomp).symm
  · exact hb.trans (morphismKernelToPrimePowerTorsion_over G H f h p n hcomp).symm

/-- Existence and uniqueness do not require a preselected factor. -/
theorem morphismKernel_existsUnique_primePowerTorsionFactor :
    ∃! a : morphismKernelCarrier G H f ⟶ (G.torsion (p ^ n)).carrier,
      a ≫ G.torsionIncl (p ^ n) = morphismKernelIncl G H f := by
  exact ⟨morphismKernelToPrimePowerTorsion G H f h p n hcomp,
    morphismKernelToPrimePowerTorsion_incl G H f h p n hcomp,
    fun a ha => morphismKernelToPrimePowerTorsion_unique G H f h p n hcomp a ha⟩
end VasiuICM.CommGroupSchemeOver
