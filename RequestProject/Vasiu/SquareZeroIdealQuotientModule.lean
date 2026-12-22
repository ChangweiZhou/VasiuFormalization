import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! The actual quotient-ring action on a square-zero ideal is constructed from
annihilation alone, without any lift of a test algebra map. -/
namespace VasiuICM.EtaleDeformation
universe u
variable {C : Type u} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)

def squareZeroIdealTorsion : Module.IsTorsionBySet C I I := by
  intro y x
  apply Subtype.ext
  change (x : C) * (y : C) = 0
  apply Ideal.mem_bot.mp
  rw [← hI,pow_two]
  exact Ideal.mul_mem_mul x.property y.property

def squareZeroIdealQuotientModule : Module (C ⧸ I) I :=
  (squareZeroIdealTorsion I hI).module

-- (Lean v4.31) the unused `local instance squareZeroIdealLocalQuotientModule` is removed: an
-- instance whose hypothesis `hI` cannot be found by instance search is now rejected.

@[simp] theorem squareZeroIdeal_mk_smul (c : C) (y : I) :
    letI := squareZeroIdealQuotientModule I hI
    Ideal.Quotient.mk I c • y = c • y := rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.squareZeroIdealTorsion
#print axioms VasiuICM.EtaleDeformation.squareZeroIdeal_mk_smul
