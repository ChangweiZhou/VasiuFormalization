import RequestProject.Vasiu.FramedThreeSectionsLocalProj

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical structural map of this actual polynomial Proj. Only the
native coefficient algebra R → degree-zero ring is needed here. -/
def threeProjectiveSpaceToSpec (R : Type u) [CommRing R] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) R) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 3) R 0)))

/-- Exact structural readback of the native projective morphism constructed
from normalized coordinates. -/
theorem threeCoordinatesToProj_toSpec
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    threeCoordinatesToProj X ρ a j hj ≫ threeProjectiveSpaceToSpec R =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) := by
  have he : ((MvPolynomial.eval₂Hom ρ a).comp
      (algebraMap (MvPolynomial.homogeneousSubmodule (Fin 3) R 0)
        (MvPolynomial (Fin 3) R))).comp
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 3) R 0)) = ρ := by
    ext r
    simp only [RingHom.comp_apply,SetLike.GradeZero.algebraMap_apply,
      SetLike.GradeZero.coe_algebraMap,MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C]
  unfold threeCoordinatesToProj threeProjectiveSpaceToSpec
  rw [← Category.assoc,Proj.fromOfGlobalSections_toSpecZero]
  simp only [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,he]

/-- Literal compatibility with the actual base morphism, before any affine
base identification. -/
theorem relativeThreeCoordinatesToProj_toSpec
    {S X : Scheme.{u}} (p : X ⟶ S)
    (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    relativeThreeCoordinatesToProj p a j hj ≫ threeProjectiveSpaceToSpec Γ(S,⊤) =
      p ≫ S.toSpecΓ := by
  rw [relativeThreeCoordinatesToProj,threeCoordinatesToProj_toSpec]
  exact (Scheme.toSpecΓ_naturality p).symm

/-- For an affine base the preceding canonical structure is an actual map
back to S, using its native isoSpec, not a chosen ring identification. -/
def threeProjectiveSpaceOverAffine (S : Scheme.{u}) [IsAffine S] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) ⟶ S :=
  threeProjectiveSpaceToSpec Γ(S,⊤) ≫ S.isoSpec.inv

theorem relativeThreeCoordinatesToProj_over_affine
    {S X : Scheme.{u}} [IsAffine S] (p : X ⟶ S)
    (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    relativeThreeCoordinatesToProj p a j hj ≫ threeProjectiveSpaceOverAffine S = p := by
  rw [threeProjectiveSpaceOverAffine,← Category.assoc,relativeThreeCoordinatesToProj_toSpec]
  simp only [Category.assoc,← Scheme.isoSpec_hom,Iso.hom_inv_id,Category.comp_id]

/-- In particular each actual framed chart map is a morphism over the
original affine base. This supplies no overlap or embedding assertion. -/
theorem framedThreeSectionsLocalProj_over_affine
    {S X : Scheme.{u}} [IsAffine S] (p : X ⟶ S) (M : X.Modules)
    (s : Fin 3 → Γ(M,⊤)) (U : X.Opens) (η : Γ(M,U))
    (hη : Scheme.Modules.IsFrameOn η U) (j : Fin 3)
    (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    framedThreeSectionsLocalProj p M s U η hη j hj ≫ threeProjectiveSpaceOverAffine S =
      U.ι ≫ p :=
  relativeThreeCoordinatesToProj_over_affine (U.ι ≫ p) _ _ _

end VasiuICM
#print axioms VasiuICM.threeCoordinatesToProj_toSpec
#print axioms VasiuICM.framedThreeSectionsLocalProj_over_affine
