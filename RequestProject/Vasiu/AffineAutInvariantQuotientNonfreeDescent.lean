import RequestProject.Vasiu.FiniteInvariantQuotientSchemeDescent
import RequestProject.Vasiu.AffineAutInvariantQuotientInvariance

/-! all-target descent for the invariant quotient of the SAME
original affine scheme and its ACTUAL native over-base action. No freeness,
disjoint graphs, local finite presentation, flatness or separated target.
 -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G] [Finite G]
variable (ρ : G →* Aut (Over.mk p))

/-- The two inverses in coordinate action and Spec action cancel, so the
transported morphism is invariant under exactly the original group action. -/
theorem affineAutInvariant_original_invariant_to_spec {Z : Scheme}
    (f : X ⟶ Z) (hf : ∀ g : G, (ρ g).asIso.hom.left ≫ f = f) :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    letI := affineAutSectionsSMulCommClass p ρ
    ∀ g : G, (specAction O Γ(X,⊤) G g).toHom ≫ (X.isoSpec.inv ≫ f) =
      X.isoSpec.inv ≫ f := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  intro g
  rw [specAction_toHom]
  change Spec.map (CommRingCat.ofHom (affineAutSectionsRingMap p ρ g⁻¹).toRingHom) ≫
    (X.isoSpec.inv ≫ f) = X.isoSpec.inv ≫ f
  rw [←Category.assoc,affineAutSectionsRingMap_spec,inv_inv,Category.assoc,hf]

/-- Actual arbitrary-target universality of the original affine quotient,
including possibly nonfree finite actions. -/
theorem affineAutInvariantQuotient_nonfree_descent {Z : Scheme}
    (f : X ⟶ Z) (hf : ∀ g : G, (ρ g).asIso.hom.left ≫ f = f) :
    ∃! h : affineAutInvariantQuotient p ρ ⟶ Z,
      affineAutInvariantQuotientProjection p ρ ≫ h = f := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  obtain ⟨h,hh,hunique⟩ := quotientProj_descent_arbitrary_scheme O Γ(X,⊤) G
    (X.isoSpec.inv ≫ f) (affineAutInvariant_original_invariant_to_spec p ρ f hf)
  refine ⟨h,?_,?_⟩
  · change (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ≫ h = f
    rw [Category.assoc,hh,X.isoSpec.hom_inv_id_assoc]
  · intro h' hh'
    apply hunique h'
    have hc := congrArg (fun k : X ⟶ Z => X.isoSpec.inv ≫ k) hh'
    change X.isoSpec.inv ≫ ((X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ≫ h') =
      X.isoSpec.inv ≫ f at hc
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using! hc

/-- The projection is integral and surjective independently of freeness.
This does NOT assert finite etaleness for ramified/stabilized actions. -/
theorem affineAutInvariantQuotientProjection_integral_surjective :
    IsIntegralHom (affineAutInvariantQuotientProjection p ρ) ∧
      Surjective (affineAutInvariantQuotientProjection p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI : Surjective (quotientProj O Γ(X,⊤) G) :=
    invariantQuotientProjection_surjective O Γ(X,⊤) G
  change IsIntegralHom (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ∧
    Surjective (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G)
  exact ⟨inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.affineAutInvariant_original_invariant_to_spec
#print axioms VasiuICM.affineAutInvariantQuotient_nonfree_descent
#print axioms VasiuICM.affineAutInvariantQuotientProjection_integral_surjective
