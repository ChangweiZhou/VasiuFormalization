import RequestProject.Vasiu.PartialLaurentExponentAlgebra
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! The intrinsic integer grading of the actual partial Laurent ring: a
weight component has precisely the basis of admissible exponents of that
weight. Identification with projective homogeneous-localization sections
is a separate geometric bridge, not assumed here. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N))

def partialLaurentWeight : partialLaurentExponent N J →+ ℤ where
  toFun e := ∑ i, e.val i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

variable (R : Type u) [CommRing R]
abbrev partialLaurentWeightComponent (n : ℤ) : Submodule R (PartialLaurentRing N J R) :=
  AddMonoidAlgebra.gradeBy R (partialLaurentWeight N J) n

def partialLaurentWeightComponentEquiv (n : ℤ) :
    partialLaurentWeightComponent N J R n ≃ₗ[R]
      ({e : partialLaurentExponent N J | partialLaurentWeight N J e = n} →₀ R) :=
  AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) {e | partialLaurentWeight N J e = n}

def partialLaurentWeightComponentBasis (n : ℤ) :
    Module.Basis {e : partialLaurentExponent N J | partialLaurentWeight N J e = n}
      R (partialLaurentWeightComponent N J R n) :=
  Finsupp.basisSingleOne.map (partialLaurentWeightComponentEquiv N J R n).symm

theorem partialLaurent_single_mem_weight (e : partialLaurentExponent N J) (r : R) :
    AddMonoidAlgebra.single e r ∈ partialLaurentWeightComponent N J R (partialLaurentWeight N J e) :=
  AddMonoidAlgebra.single_mem_gradeBy _ _ _

end VasiuICM
#print axioms VasiuICM.partialLaurentWeightComponentEquiv
#print axioms VasiuICM.partialLaurentWeightComponentBasis
