import RequestProject.Vasiu.ProjectiveIdealQuotientTransitionDifferential
import RequestProject.Vasiu.ProjectiveIdealQuotientCechComplex

/-! Native cochain transitions for the SAME projective quotient complexes,
induced by original ideal inclusions and canonical quotient factor maps.
No identification with a coefficient-thickening scheme is asserted here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] complexQuotientCommRing complexQuotientAlgebra
  complexQuotientModule complexQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable {I J K : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

def projectiveIdealQuotientTransitionLinear (h : I ≤ J) (q : ℕ) :
    ProjectiveIdealQuotientCechTerm N R I q →ₗ[R] ProjectiveIdealQuotientCechTerm N R J q :=
  LinearMap.pi fun S =>
    (projectiveIdealLaurentInclusionQuotient N R h (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)).toLinearMap.comp (LinearMap.proj S)

theorem projectiveIdealQuotientTransitionLinear_apply (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealQuotientTransitionLinear N R h q s =
      projectiveIdealQuotientCechInclusionMap N R h q s := by
  funext S
  exact (projectiveIdealQuotientCechInclusionMap_canonical N R h q s S).symm

theorem projectiveIdealQuotientTransitionLinear_differential (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealQuotientTransitionLinear N R h (q+1)
        (projectiveIdealQuotientCechDifferentialLinear N R I q s) =
      projectiveIdealQuotientCechDifferentialLinear N R J q
        (projectiveIdealQuotientTransitionLinear N R h q s) := by
  rw [projectiveIdealQuotientTransitionLinear_apply,projectiveIdealQuotientTransitionLinear_apply]
  exact projectiveIdealQuotientCechInclusionMap_differential R h q s

theorem projectiveIdealQuotientTransition_component_comm (h : I ≤ J) (q : ℕ) :
    ModuleCat.ofHom (projectiveIdealQuotientTransitionLinear N R h q) ≫
        (projectiveIdealQuotientCechComplex N R J).d q (q+1) =
      (projectiveIdealQuotientCechComplex N R I).d q (q+1) ≫
        ModuleCat.ofHom (projectiveIdealQuotientTransitionLinear N R h (q+1)) := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp,
    projectiveIdealQuotientCechComplex_d,projectiveIdealQuotientCechComplex_d]
  apply LinearMap.ext
  intro s
  exact (projectiveIdealQuotientTransitionLinear_differential N R h q s).symm

def projectiveIdealQuotientCochainTransition (h : I ≤ J) :
    projectiveIdealQuotientCechComplex N R I ⟶ projectiveIdealQuotientCechComplex N R J where
  f q := ModuleCat.ofHom (projectiveIdealQuotientTransitionLinear N R h q)
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    exact projectiveIdealQuotientTransition_component_comm N R h i

@[simp] theorem projectiveIdealQuotientCochainTransition_f (h : I ≤ J) (q : ℕ) :
    ((projectiveIdealQuotientCochainTransition N R h).f q).hom =
      projectiveIdealQuotientTransitionLinear N R h q := rfl

theorem projectiveIdealQuotientCochainTransition_id (I) :
    projectiveIdealQuotientCochainTransition N R (le_rfl : I ≤ I) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext S
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (s S)
  change projectiveIdealLaurentInclusionQuotient N R le_rfl _ _ (s S) = s S
  rw [← ha]
  rfl

theorem projectiveIdealQuotientCochainTransition_comp (h : I ≤ J) (k : J ≤ K) :
    projectiveIdealQuotientCochainTransition N R h ≫
        projectiveIdealQuotientCochainTransition N R k =
      projectiveIdealQuotientCochainTransition N R (h.trans k) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext S
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (s S)
  change projectiveIdealLaurentInclusionQuotient N R k _ _
    (projectiveIdealLaurentInclusionQuotient N R h _ _ (s S)) =
      projectiveIdealLaurentInclusionQuotient N R (h.trans k) _ _ (s S)
  rw [← ha]
  rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotientCochainTransition
#print axioms VasiuICM.projectiveIdealQuotientCochainTransition_id
#print axioms VasiuICM.projectiveIdealQuotientCochainTransition_comp
