import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalRestriction

/-! Naturality in the ORIGINAL ideal sheaf: the actual closed-subscheme
inclusion acts on the same ordered sections and quotient-Laurent terms.
The term map is transported through the proved chart equivalences; it is
not yet identified here with a separately defined algebraic quotient map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem scheme_appLE_restrictTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (z : Γ(Y,⊤)) :
    (f.appLE U V h).hom
      ((Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom z) =
      (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom (f.appTop.hom z) := by
  have hm : Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ f.appLE U V h =
      f.appTop ≫ X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op := by
    rw [Scheme.Hom.map_appLE]
    change _ = f.app ⊤ ≫ _
    rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom hm z

variable (N : ℕ) (R : Type u) [CommRing R]
variable {I J : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

theorem projectiveIdealInclusion_orderedOpen (h : I ≤ J) {m : ℕ}
    (S : OrderedLaurentIndex N m) :
    Scheme.IdealSheafData.inclusion h ⁻¹ᵁ projectiveIdealOrderedOpen N R I S =
      projectiveIdealOrderedOpen N R J S := by
  change Scheme.IdealSheafData.inclusion h ⁻¹ᵁ
    (I.subschemeι ⁻¹ᵁ polynomialProjectiveOrderedOpen N R S) = _
  rw [← Scheme.Hom.comp_preimage,Scheme.IdealSheafData.inclusion_subschemeι]

/-- Actual restriction along the original subscheme inclusion on each chart. -/
def projectiveIdealCechInclusionMap (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealCechTerm N R I q) : ProjectiveIdealCechTerm N R J q := fun S =>
  ((Scheme.IdealSheafData.inclusion h).appLE
    (projectiveIdealOrderedOpen N R I S) (projectiveIdealOrderedOpen N R J S)
    (le_of_eq (projectiveIdealInclusion_orderedOpen N R h S).symm)).hom (s S)

/-- The same map in the literal quotient-Laurent coordinates. -/
def projectiveIdealQuotientCechInclusionMap (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) : ProjectiveIdealQuotientCechTerm N R J q :=
  projectiveIdealCechQuotientEquiv N R J q
    (projectiveIdealCechInclusionMap N R h q
      ((projectiveIdealCechQuotientEquiv N R I q).symm s))

theorem projectiveIdealGlobalRestriction_inclusion (h : I ≤ J) (z : Γ(I.subscheme,⊤)) :
    projectiveIdealCechInclusionMap N R h 0 (projectiveIdealGlobalRestriction N R I z) =
      projectiveIdealGlobalRestriction N R J
        ((Scheme.IdealSheafData.inclusion h).appTop.hom z) := by
  funext S
  exact scheme_appLE_restrictTop (Scheme.IdealSheafData.inclusion h)
    (projectiveIdealOrderedOpen N R I S) (projectiveIdealOrderedOpen N R J S)
    (le_of_eq (projectiveIdealInclusion_orderedOpen N R h S).symm) z

theorem projectiveIdealGlobalToQuotient_inclusion (h : I ≤ J) (z : Γ(I.subscheme,⊤)) :
    projectiveIdealQuotientCechInclusionMap N R h 0 (projectiveIdealGlobalToQuotient N R I z) =
      projectiveIdealGlobalToQuotient N R J
        ((Scheme.IdealSheafData.inclusion h).appTop.hom z) := by
  unfold projectiveIdealQuotientCechInclusionMap projectiveIdealGlobalToQuotient
  rw [AddEquiv.symm_apply_apply,projectiveIdealGlobalRestriction_inclusion]

end VasiuICM
#print axioms VasiuICM.projectiveIdealGlobalToQuotient_inclusion
