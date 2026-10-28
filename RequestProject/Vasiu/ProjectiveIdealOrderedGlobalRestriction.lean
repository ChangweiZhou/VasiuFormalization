import RequestProject.Vasiu.ProjectiveIdealOrderedCech

/-! Global sections of the original closed subscheme inject into the actual
ordered quotient-chart zero-cocycles, by its literal pulled-back finite cover. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem additiveEquiv_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : e 0 = 0 := map_zero e

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

local instance globalRestrictionQuotientCommRing (J : Finset (Fin N)) (hJ : J.Nonempty) :
    CommRing (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.commRing (projectiveIdealLaurentOverlap N J R I hJ)


theorem projectiveIdealOrderedOpen_cover :
    (⨆ S : OrderedLaurentIndex N 1, projectiveIdealOrderedOpen N R I S) = ⊤ := by
  change (⨆ S : OrderedLaurentIndex N 1, I.subschemeι ⁻¹ᵁ polynomialProjectiveOrderedOpen N R S) = ⊤
  rw [← Scheme.Hom.preimage_iSup,polynomialProjectiveOrderedOpen_cover,Scheme.Hom.preimage_top]

def projectiveIdealGlobalRestriction (z : Γ(I.subscheme,⊤)) :
    ProjectiveIdealCechTerm N R I 0 := fun S =>
  (I.subscheme.presheaf.map (homOfLE (show projectiveIdealOrderedOpen N R I S ≤ ⊤ from le_top)).op).hom z

theorem projectiveIdeal_restrictGlobal_comp {U V : I.subscheme.Opens}
    (h : V ≤ U) (z : Γ(I.subscheme,⊤)) :
    (I.subscheme.presheaf.map (homOfLE h).op).hom
      ((I.subscheme.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom z) =
    (I.subscheme.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom z := by
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  rfl

theorem projectiveIdealGlobalRestriction_cocycle (z : Γ(I.subscheme,⊤)) :
    projectiveIdealCechDifferential N R I (projectiveIdealGlobalRestriction N R I z) = 0 := by
  funext S
  simp only [projectiveIdealCechDifferential,projectiveIdealGlobalRestriction]
  change (∑ j : Fin 2, _) = (0 : Γ(I.subscheme,projectiveIdealOrderedOpen N R I S))
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,neg_one_zsmul]
  rw [projectiveIdeal_restrictGlobal_comp,projectiveIdeal_restrictGlobal_comp]
  exact add_neg_cancel _

theorem projectiveIdealGlobalRestriction_injective :
    Function.Injective (projectiveIdealGlobalRestriction N R I) := by
  intro z w h
  apply I.subscheme.sheaf.eq_of_locally_eq'
    (projectiveIdealOrderedOpen N R I (m := 1)) ⊤ (fun S => homOfLE le_top)
    (by rw [projectiveIdealOrderedOpen_cover])
  intro S
  exact congrFun h S

def projectiveIdealGlobalToQuotient (z : Γ(I.subscheme,⊤)) :
    ProjectiveIdealQuotientCechTerm N R I 0 :=
  projectiveIdealCechQuotientEquiv N R I 0 (projectiveIdealGlobalRestriction N R I z)

theorem projectiveIdealGlobalToQuotient_injective :
    Function.Injective (projectiveIdealGlobalToQuotient N R I) :=
  (projectiveIdealCechQuotientEquiv N R I 0).injective.comp
    (projectiveIdealGlobalRestriction_injective N R I)

theorem projectiveIdealGlobalToQuotient_cocycle (z : Γ(I.subscheme,⊤)) :
    projectiveIdealQuotientCechDifferential N R I (projectiveIdealGlobalToQuotient N R I z) =
      (fun S => Ideal.Quotient.mk
        (projectiveIdealLaurentOverlap N (orderedLaurentCoordinateSet S) R I
          (orderedLaurentCoordinateSet_nonempty S))
        (⟨(0 : PartialLaurentRing N (orderedLaurentCoordinateSet S) R),
          (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0).zero_mem⟩)) := by
  rw [projectiveIdealGlobalToQuotient,← projectiveIdealCechQuotientEquiv_differential,
    projectiveIdealGlobalRestriction_cocycle]
  exact additiveEquiv_zero (A := ProjectiveIdealCechTerm N R I 1)
    (B := ProjectiveIdealQuotientCechTerm N R I 1)
    (projectiveIdealCechQuotientEquiv N R I 1)

end VasiuICM
#print axioms VasiuICM.projectiveIdealGlobalToQuotient_injective
#print axioms VasiuICM.projectiveIdealGlobalToQuotient_cocycle
