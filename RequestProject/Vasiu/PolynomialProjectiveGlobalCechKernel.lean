import RequestProject.Vasiu.PolynomialProjectiveCoordinateCover
import RequestProject.Vasiu.ActualCechH0Kernel

/-! Native sheaf gluing identifies actual global structure sections with the
actual all-pairs Cech H0 kernel. Scalars remain the literal structural
p.appLE action over Γ(Spec R,top). No finite-generation premise is assumed;
comparison with the ordered two-face kernel is a separate indexing bridge. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]

abbrev PolynomialProjectiveScheme := Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)

def polynomialProjectiveStructure : PolynomialProjectiveScheme N R ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin N) R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin N) R 0)))

abbrev polynomialProjectiveStructureModule : (PolynomialProjectiveScheme N R).Modules :=
  SheafOfModules.unit (PolynomialProjectiveScheme N R).ringCatSheaf

abbrev polynomialProjectiveCoordinateOpen (i : Fin N) : (PolynomialProjectiveScheme N R).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R) (MvPolynomial.X i)

def polynomialProjectiveGlobalCechKernelEquiv :
    ActualCech.baseSections (polynomialProjectiveStructure N R) (polynomialProjectiveStructureModule N R) ⊤
      ≃ₗ[Γ(Spec (.of R),⊤)]
    LinearMap.ker (ActualCech.differential (polynomialProjectiveStructure N R)
      (polynomialProjectiveStructureModule N R) (polynomialProjectiveCoordinateOpen N R)) :=
  ActualCech.globalSectionsKernelEquiv _ _ _ (polynomialProjectiveSpace_coordinate_cover N R)

@[simp] theorem polynomialProjectiveGlobalCechKernelEquiv_apply
    (z : ActualCech.baseSections (polynomialProjectiveStructure N R)
      (polynomialProjectiveStructureModule N R) ⊤) (i : Fin N) :
    (polynomialProjectiveGlobalCechKernelEquiv N R z).val i =
      (PolynomialProjectiveScheme N R).presheaf.map
        (homOfLE (show polynomialProjectiveCoordinateOpen N R i ≤ ⊤ from le_top)).op z := rfl

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveGlobalCechKernelEquiv
