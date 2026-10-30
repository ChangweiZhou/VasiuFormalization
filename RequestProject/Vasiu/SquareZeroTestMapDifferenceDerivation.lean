import RequestProject.Vasiu.SquareZeroIdealQuotientModule
import RequestProject.Vasiu.SquareZeroLiftDifferenceCocycle
import Mathlib.Tactic.LinearCombination

/-! Actual differences of local lifts, valued in the ideal with B-action induced
ONLY by the original B→C/I test map. Neither the action nor the module assumes B→C. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)

def squareZeroTestModule : Module B I :=
  letI := squareZeroIdealQuotientModule I hI
  Module.compHom I φ.toRingHom

theorem testMapScalarTower :
    letI := squareZeroTestModule I hI φ
    IsScalarTower R B I := by
  letI := squareZeroIdealQuotientModule I hI
  letI := squareZeroTestModule I hI φ
  letI : IsScalarTower R (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  constructor
  intro r b y
  change φ (r • b) • y = r • (φ b • y)
  rw [map_smul]
  exact smul_assoc r (φ b) y

theorem testMap_smul_readback (f : B →ₐ[R] C)
    (hf : (Ideal.Quotient.mkₐ R I).comp f = φ) (x : B) (y : I) :
    letI := squareZeroTestModule I hI φ
    ((x • y : I) : C) = f x * (y : C) := by
  letI := squareZeroIdealQuotientModule I hI
  letI := squareZeroTestModule I hI φ
  change ((φ x • y : I) : C) = f x * (y : C)
  have hx : φ x = Ideal.Quotient.mk I (f x) :=
    (DFunLike.congr_fun hf x).symm
  rw [hx]
  rfl

/-- A genuine derivation for the action induced by the original quotient test map. -/
def testMapDifferenceDerivation (f g : B →ₐ[R] C)
    (hf : (Ideal.Quotient.mkₐ R I).comp f = φ)
    (hg : (Ideal.Quotient.mkₐ R I).comp g = φ) :
    letI := squareZeroTestModule I hI φ
    Derivation R B I := by
  letI := squareZeroTestModule I hI φ
  let d := diffToIdealOfQuotientCompEq I f g (hf.trans hg.symm)
  refine { d with map_one_eq_zero' := ?_, leibniz' := ?_ }
  · apply Subtype.ext
    change f 1 - g 1 = 0
    simp
  · intro x y
    apply Subtype.ext
    change f (x*y) - g (x*y) = ((x • d y : I) : C) + ((y • d x : I) : C)
    rw [testMap_smul_readback I hI φ g hg,
      testMap_smul_readback I hI φ g hg]
    have hz : (f x - g x) * (f y - g y) = 0 := by
      apply Ideal.mem_bot.mp
      rw [← hI,pow_two]
      exact Ideal.mul_mem_mul (d x).property (d y).property
    change f (x*y) - g (x*y) = g x * (f y - g y) + g y * (f x - g x)
    rw [map_mul,map_mul]
    linear_combination hz

@[simp] theorem testMapDifferenceDerivation_apply (f g : B →ₐ[R] C)
    (hf : (Ideal.Quotient.mkₐ R I).comp f = φ)
    (hg : (Ideal.Quotient.mkₐ R I).comp g = φ) (x : B) :
    letI := squareZeroTestModule I hI φ
    (testMapDifferenceDerivation I hI φ f g hf hg x : C) = f x - g x := rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.testMap_smul_readback
#print axioms VasiuICM.EtaleDeformation.testMapDifferenceDerivation

#print axioms VasiuICM.EtaleDeformation.testMapScalarTower
