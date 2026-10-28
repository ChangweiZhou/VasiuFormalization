import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalRestriction
import RequestProject.Vasiu.ProjectiveIdealLaurentQuotientScalar

/-! Original structural R-linearity of the actual closed-subscheme global
restriction, into the literal ordered quotient-chart kernel. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

def structuralSectionsRestrictionAlgHom {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    letI := p.sectionsAlgebra U
    letI := p.sectionsAlgebra V
    Γ(X,U) →ₐ[R] Γ(X,V) := by
  letI := p.sectionsAlgebra U
  letI := p.sectionsAlgebra V
  refine { (X.presheaf.map (homOfLE h).op).hom with commutes' := ?_ }
  intro r
  have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (p.constToPresheaf.naturality (homOfLE h).op)) r
  exact hc.symm

private def signedSumLinear {R A B : Type*} [CommRing R] [AddCommGroup A]
    [AddCommGroup B] [Module R A] [Module R B] {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (f : ι → A →ₗ[R] B) : A →ₗ[R] B where
  toFun a := ∑ i, w i • f i a
  map_add' a b := by simp only [map_add,smul_add,Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact smul_comm (w i) r (f i a)

private theorem quotient_mk_zero {B : Type*} [CommRing B] (J : Ideal B) :
    Ideal.Quotient.mk J 0 = 0 := map_zero (Ideal.Quotient.mk J)

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

local instance globalQuotientCommRing (J : Finset (Fin N)) (hJ : J.Nonempty) :
    CommRing (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.commRing (projectiveIdealLaurentOverlap N J R I hJ)

local instance globalQuotientAlgebra (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Algebra R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.algebra R

local instance globalQuotientModule (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Module R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  (globalQuotientAlgebra N R I J hJ).toModule

local instance globalQuotientTermModule (q : ℕ) :
    Module R (ProjectiveIdealQuotientCechTerm N R I q) :=
  Pi.module (OrderedLaurentIndex N (q+1))
    (fun S => ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)) R


def projectiveIdealQuotientCechDifferentialLinear (q : ℕ) :
    ProjectiveIdealQuotientCechTerm N R I q →ₗ[R]
      ProjectiveIdealQuotientCechTerm N R I (q+1) :=
  LinearMap.pi fun S => signedSumLinear (R := R)
    (A := ProjectiveIdealQuotientCechTerm N R I q)
    (B := ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S))
    (fun j : Fin (q+2) => (-1 : ℤ)^j.val)
    (fun j => (projectiveIdealLaurentQuotientRestriction R I
      (orderedLaurentCoordinateSet_face_subset S j)
      (orderedLaurentCoordinateSet_nonempty (orderedLaurentFace S j))
      (orderedLaurentCoordinateSet_nonempty S)).toLinearMap.comp
        (LinearMap.proj (orderedLaurentFace S j)))

def projectiveIdealGlobalToQuotientLinear :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
    Γ(I.subscheme,⊤) →ₗ[R] ProjectiveIdealQuotientCechTerm N R I 0 := by
  let p := I.subschemeι ≫ polynomialProjectiveStructure N R
  letI := p.sectionsAlgebra ⊤
  exact LinearMap.pi fun S => by
    letI := p.sectionsAlgebra (projectiveIdealOrderedOpen N R I S)
    exact (projectiveIdealLaurentQuotientSectionsAlgEquiv N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)).toLinearMap.comp
      (structuralSectionsRestrictionAlgHom p
        (show projectiveIdealOrderedOpen N R I S ≤ ⊤ from le_top)).toLinearMap

def projectiveIdealGlobalToQuotientKernel :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
    Γ(I.subscheme,⊤) →ₗ[R] LinearMap.ker (projectiveIdealQuotientCechDifferentialLinear N R I 0) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra ⊤
  refine (projectiveIdealGlobalToQuotientLinear N R I).codRestrict _ fun z => ?_
  change projectiveIdealQuotientCechDifferential N R I
    (projectiveIdealGlobalToQuotient N R I z) = _
  funext S
  exact (congrFun (projectiveIdealGlobalToQuotient_cocycle N R I z) S).trans
    (quotient_mk_zero (projectiveIdealLaurentOverlap N (orderedLaurentCoordinateSet S) R I
      (orderedLaurentCoordinateSet_nonempty S)))

theorem projectiveIdealGlobalToQuotientKernel_injective :
    Function.Injective (projectiveIdealGlobalToQuotientKernel N R I) := by
  intro z w h
  exact projectiveIdealGlobalToQuotient_injective N R I
    (congrArg Subtype.val h)

end VasiuICM
#print axioms VasiuICM.projectiveIdealGlobalToQuotientKernel
#print axioms VasiuICM.projectiveIdealGlobalToQuotientKernel_injective
