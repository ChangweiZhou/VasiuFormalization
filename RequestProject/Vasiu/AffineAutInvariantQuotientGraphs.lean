import RequestProject.Vasiu.AffineAutInvariantQuotientInvariance

/-! Literal action graphs in the self-fibre-product of the ACTUAL invariant
projection. Label g uses scheme g⁻¹, matching the canonical ring tensor map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G]
variable (ρ : G →* Aut (Over.mk p))

def affineAutInvariantQuotientGraph (g : G) :
    X ⟶ pullback (affineAutInvariantQuotientProjection p ρ)
      (affineAutInvariantQuotientProjection p ρ) :=
  pullback.lift (𝟙 X) (ρ g⁻¹).asIso.hom.left
    (by simpa only [Category.id_comp] using!
      (affineAutInvariantQuotientProjection_invariant p ρ g⁻¹).symm)

@[reassoc] theorem affineAutInvariantQuotientGraph_fst (g : G) :
    affineAutInvariantQuotientGraph p ρ g ≫ pullback.fst _ _ = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc] theorem affineAutInvariantQuotientGraph_snd (g : G) :
    affineAutInvariantQuotientGraph p ρ g ≫ pullback.snd _ _ = (ρ g⁻¹).asIso.hom.left :=
  pullback.lift_snd _ _ _

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientGraph_fst
#print axioms VasiuICM.affineAutInvariantQuotientGraph_snd
