import RequestProject.Reuse.ScalarExtensionSquare

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable (f : R →+* S) (g : R →+* A) (h : S →+* B) (j : A →+* B)
variable (hsquare : h.comp f = j.comp g)
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Ring-hom square receiver with both tower proofs produced from the exact commuting square. -/
def ringHomScalarExtensionSquare :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R A := g.toAlgebra
  letI : Algebra S B := h.toAlgebra
  letI : Algebra A B := j.toAlgebra
  letI : Algebra R B := (h.comp f).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' hsquare
  scalarExtensionSquare R S A B M

/-- Inferred exact pure-tensor readback preserves all five algebra dictionaries. -/
def ringHomScalarExtensionSquare_tmul (b : B) (s : S) (m : M) :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R A := g.toAlgebra
  letI : Algebra S B := h.toAlgebra
  letI : Algebra A B := j.toAlgebra
  letI : Algebra R B := (h.comp f).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' hsquare
  scalarExtensionSquare_tmul R S A B M b s m

/-- Inferred exact inverse readback, with no supplied comparison isomorphism. -/
def ringHomScalarExtensionSquare_symm_tmul (b : B) (a : A) (m : M) :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R A := g.toAlgebra
  letI : Algebra S B := h.toAlgebra
  letI : Algebra A B := j.toAlgebra
  letI : Algebra R B := (h.comp f).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' hsquare
  scalarExtensionSquare_symm_tmul R S A B M b a m
end VasiuICM
#print axioms VasiuICM.ringHomScalarExtensionSquare
#print axioms VasiuICM.ringHomScalarExtensionSquare_tmul
#print axioms VasiuICM.ringHomScalarExtensionSquare_symm_tmul
