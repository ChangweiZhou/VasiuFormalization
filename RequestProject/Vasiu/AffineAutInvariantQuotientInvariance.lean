import RequestProject.Vasiu.AffineAutInvariantQuotientGeometry

/-! The literal local invariant projection is invariant under the ORIGINAL
scheme action, not its opposite. The ring-action inverse convention cancels
exactly with Spec's action convention through the same isoSpec comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G]
variable (ρ : G →* Aut (Over.mk p))

@[reassoc] theorem affineAutInvariantQuotientProjection_invariant (g : G) :
    (ρ g).asIso.hom.left ≫ affineAutInvariantQuotientProjection p ρ =
      affineAutInvariantQuotientProjection p ρ := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  have hi := quotientProj_invariant O Γ(X,⊤) G g
  rw [specAction_toHom] at hi
  change Spec.map (CommRingCat.ofHom
    (affineAutSectionsRingMap p ρ g⁻¹).toRingHom) ≫ quotientProj O Γ(X,⊤) G =
      quotientProj O Γ(X,⊤) G at hi
  have hs := affineAutSectionsRingMap_spec p ρ g⁻¹
  simp only [inv_inv] at hs
  apply (cancel_epi X.isoSpec.inv).mp
  change X.isoSpec.inv ≫ ((ρ g).asIso.hom.left ≫ (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G)) =
    X.isoSpec.inv ≫ (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G)
  simp only [← Category.assoc]
  rw [← hs]
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using! hi

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientProjection_invariant
