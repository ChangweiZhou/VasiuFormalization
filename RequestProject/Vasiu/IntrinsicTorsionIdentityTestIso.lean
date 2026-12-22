import RequestProject.Crystalline.IntrinsicDrinfeldBasisKernelGeometry

/-! The existing torsion-ideal pullback isomorphism at the identity test,
with its literal ambient inclusion readback. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
local notation "S" => Spec (CommRingCat.of R)

def torsionIdealIdentityIso (m : ℕ) :
    (G.torsionIdealOver m (𝟙 S)).subscheme ≅ (G.torsion m).carrier :=
  (G.isPullback_torsionIdealToTorsion m (𝟙 S)).isoPullback ≪≫
    asIso (pullback.fst (G.torsion m).hom (𝟙 S))

 @[reassoc] theorem torsionIdealIdentityIso_incl (m : ℕ) :
    (G.torsionIdealIdentityIso m).hom ≫ G.torsionIncl m =
      (G.torsionIdealOver m (𝟙 S)).subschemeι ≫ pullback.fst G.hom (𝟙 S) := by
  simp only [torsionIdealIdentityIso, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [(G.isPullback_torsionIdealToTorsion m (𝟙 S)).isoPullback_hom_fst_assoc,
    G.torsionIdealToTorsion_incl]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionIdealIdentityIso_incl
