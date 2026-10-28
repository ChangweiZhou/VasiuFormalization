import RequestProject.Vasiu.ProjectiveIdealKernelNaturality

/-! The original ideal inclusion acts by the CANONICAL algebraic quotient
factor map on each literal Laurent chart, not merely a transported map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem scheme_appLE_eq_app_of_hom_eq {X Y : Scheme.{u}} (f g : X ⟶ Y)
    (e : f = g) (U : Y.Opens) (h : g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) :
    f.appLE U (g ⁻¹ᵁ U) h = g.app U := by
  subst g
  exact Scheme.Hom.appLE_eq_app f

theorem subschemeInclusion_appLE_comp {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (U : X.Opens)
    (he : J.subschemeι ⁻¹ᵁ U ≤ Scheme.IdealSheafData.inclusion h ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ U)) :
    I.subschemeι.app U ≫ (Scheme.IdealSheafData.inclusion h).appLE
      (I.subschemeι ⁻¹ᵁ U) (J.subschemeι ⁻¹ᵁ U) he = J.subschemeι.app U := by
  rw [← Scheme.Hom.comp_appLE]
  exact scheme_appLE_eq_app_of_hom_eq _ _
    (Scheme.IdealSheafData.inclusion_subschemeι h) U he

variable (N : ℕ) (R : Type u) [CommRing R]
variable {I J : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData}

theorem projectiveIdealLaurentOverlap_mono (h : I ≤ J)
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    projectiveIdealLaurentOverlap N S R I hS ≤ projectiveIdealLaurentOverlap N S R J hS :=
  Ideal.map_mono ((Scheme.IdealSheafData.ideal_mono h) (projectiveLaurentAffineOpen N R S hS))

def projectiveIdealLaurentInclusionQuotient (h : I ≤ J)
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    ProjectiveIdealLaurentQuotient N R I S hS →ₐ[R] ProjectiveIdealLaurentQuotient N R J S hS :=
  Ideal.Quotient.factorₐ R (projectiveIdealLaurentOverlap_mono N R h S hS)

theorem projectiveIdealLaurentInclusionQuotient_sections (h : I ≤ J)
    (S : Finset (Fin N)) (hS : S.Nonempty)
    (he : J.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R S hS).1 ≤
      Scheme.IdealSheafData.inclusion h ⁻¹ᵁ
        (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R S hS).1))
    (s : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R S hS).1)) :
    projectiveIdealLaurentQuotientSectionsEquiv N R J S hS
      ((Scheme.IdealSheafData.inclusion h).appLE _ _ he s) =
      projectiveIdealLaurentInclusionQuotient N R h S hS
        (projectiveIdealLaurentQuotientSectionsEquiv N R I S hS s) := by
  obtain ⟨a,rfl⟩ := I.subschemeι_app_surjective (projectiveLaurentAffineOpen N R S hS) s
  have ha := ConcreteCategory.congr_hom
    (subschemeInclusion_appLE_comp h (projectiveLaurentAffineOpen N R S hS).1 he) a
  change (Scheme.IdealSheafData.inclusion h).appLE _ _ he
      (I.subschemeι.app (projectiveLaurentAffineOpen N R S hS).1 a) =
      J.subschemeι.app (projectiveLaurentAffineOpen N R S hS).1 a at ha
  rw [ha]
  change (projectiveIdealLaurentQuotientSectionsEquiv N R J S hS).toRingHom
      ((J.subschemeι.app (projectiveLaurentAffineOpen N R S hS).1).hom a) =
    projectiveIdealLaurentInclusionQuotient N R h S hS
      ((projectiveIdealLaurentQuotientSectionsEquiv N R I S hS).toRingHom
        ((I.subschemeι.app (projectiveLaurentAffineOpen N R S hS).1).hom a))
  rw [projectiveIdealLaurentQuotientSectionsEquiv_app,
    projectiveIdealLaurentQuotientSectionsEquiv_app]
  rfl

theorem projectiveIdealQuotientCechInclusionMap_canonical (h : I ≤ J) (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) (S : OrderedLaurentIndex N (q+1)) :
    projectiveIdealQuotientCechInclusionMap N R h q s S =
      projectiveIdealLaurentInclusionQuotient N R h (orderedLaurentCoordinateSet S)
        (orderedLaurentCoordinateSet_nonempty S) (s S) := by
  change projectiveIdealLaurentQuotientSectionsEquiv N R J _ _
    ((Scheme.IdealSheafData.inclusion h).appLE _ _ _
      ((projectiveIdealLaurentQuotientSectionsEquiv N R I _ _).symm (s S))) = _
  rw [projectiveIdealLaurentInclusionQuotient_sections,RingEquiv.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentInclusionQuotient_sections
#print axioms VasiuICM.projectiveIdealQuotientCechInclusionMap_canonical
