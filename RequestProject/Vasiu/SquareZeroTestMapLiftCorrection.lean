import RequestProject.Vasiu.SquareZeroTestMapDifferenceDerivation
import Mathlib.Tactic.LinearCombination

/-! Actual addition of a test-map derivation to a supplied local algebra lift.
The derivation action is induced by the original B→C/I, not an invented global lift. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)
variable (f : B →ₐ[R] C) (hf : (Ideal.Quotient.mkₐ R I).comp f = φ)

def addTestMapDerivation :
    letI := squareZeroTestModule I hI φ
    Derivation R B I → (B →ₐ[R] C) := by
  letI := squareZeroTestModule I hI φ
  letI : IsScalarTower R B I := testMapScalarTower I hI φ
  intro d
  let l : B →ₗ[R] C := f.toLinearMap + (I.restrictScalars R).subtype.comp d.toLinearMap
  refine { l with map_zero' := l.map_zero, map_one' := ?_, map_mul' := ?_, commutes' := ?_ }
  · change f 1 + (d 1 : C) = 1
    simp
  · intro x y
    change f (x*y) + (d (x*y) : C) = (f x + (d x : C)) * (f y + (d y : C))
    rw [map_mul,d.leibniz]
    change f x * f y + (((x • d y : I) : C) + ((y • d x : I) : C)) = _
    rw [testMap_smul_readback I hI φ f hf,testMap_smul_readback I hI φ f hf]
    have hz : (d x : C) * (d y : C) = 0 := by
      apply Ideal.mem_bot.mp
      rw [← hI,pow_two]
      exact Ideal.mul_mem_mul (d x).property (d y).property
    linear_combination -hz
  · intro r
    change f (algebraMap R B r) + (d (algebraMap R B r) : C) = algebraMap R C r
    rw [d.map_algebraMap]
    simp

@[simp] theorem addTestMapDerivation_apply :
    letI := squareZeroTestModule I hI φ
    ∀ (d : Derivation R B I) (x : B),
      addTestMapDerivation I hI φ f hf d x = f x + (d x : C) := by
  intro d x
  rfl

theorem addTestMapDerivation_reduction :
    letI := squareZeroTestModule I hI φ
    ∀ d : Derivation R B I,
      (Ideal.Quotient.mkₐ R I).comp (addTestMapDerivation I hI φ f hf d) = φ := by
  letI := squareZeroTestModule I hI φ
  intro d
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.mk I (addTestMapDerivation I hI φ f hf d x) = φ x
  rw [addTestMapDerivation_apply,map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr (d x).property,add_zero]
  exact DFunLike.congr_fun hf x

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.addTestMapDerivation
#print axioms VasiuICM.EtaleDeformation.addTestMapDerivation_reduction
