import RequestProject.Vasiu.StalkProjectiveParameterAlignment

/-! The literal rational origin of the actual projective line and the image
of the original nonunit stalk parameter. No support or rationality premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def origin (K : Type u) [Field K] : P1Proj K :=
  genericParameterMap K K 0 (IsLocalRing.closedPoint K)

theorem genericParameterMap_closedPoint_eq_origin
    (K R : Type u) [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
    (t : R) (ht : ¬ IsUnit t) :
    genericParameterMap K R t (IsLocalRing.closedPoint R) = origin K := by
  let F := IsLocalRing.ResidueField R
  let j : R →ₐ[K] F :=
    { toRingHom := IsLocalRing.residue R
      commutes' := fun _ => rfl }
  have hjt : j t = 0 := by
    change IsLocalRing.residue R t = 0
    exact Classical.not_not.mp (fun h => ht ((IsLocalRing.residue_ne_zero_iff_isUnit t).mp h))
  have hnat := genericParameterMap_naturality K R F j t
  rw [hjt] at hnat
  have hp := congrArg (fun f : Spec (.of F) ⟶ P1Proj K =>
    f (IsLocalRing.closedPoint F)) hnat
  have hjlocal : IsLocalHom j.toRingHom := inferInstance
  dsimp only at hp
  rw [Scheme.Hom.comp_apply, Spec_closedPoint] at hp
  refine hp.trans ?_
  have hzero := genericParameterMap_naturality K K F (Algebra.ofId K F) 0
  simp only [map_zero] at hzero
  have hz := congrArg (fun f : Spec (.of F) ⟶ P1Proj K =>
    f (IsLocalRing.closedPoint F)) hzero
  dsimp only at hz
  rw [Scheme.Hom.comp_apply] at hz
  have hpoint : Spec.map (CommRingCat.ofHom (Algebra.ofId K F).toRingHom)
      (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  rw [hpoint] at hz
  exact hz.symm

end VasiuICM.ProjectiveLine

namespace VasiuICM.RationalExtension
open ProjectiveLine

theorem image_eq_origin_of_stalk_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} (x : X)
    [Algebra K (X.presheaf.stalk x)] (t : X.presheaf.stalk x) (ht : ¬ IsUnit t)
    (g : X ⟶ P1Proj K)
    (halign : X.fromSpecStalk x ≫ g = genericParameterMap K (X.presheaf.stalk x) t) :
    g x = origin K := by
  have hp := congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ P1Proj K =>
    f (IsLocalRing.closedPoint (X.presheaf.stalk x))) halign
  dsimp only at hp
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at hp
  exact hp.trans (genericParameterMap_closedPoint_eq_origin K (X.presheaf.stalk x) t ht)

theorem image_eq_origin_of_original_generic_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) (t : X.presheaf.stalk x) (ht : ¬ IsUnit t)
    (g : X ⟶ P1Proj K) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    X.fromSpecStalk (genericPoint X) ≫ g =
      genericParameterMap K X.functionField (algebraMap (X.presheaf.stalk x) X.functionField t) →
    g x = origin K := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  intro hg
  exact image_eq_origin_of_stalk_alignment K x t ht g
    (stalk_projectiveParameter_alignment K sX x t g hg)

end VasiuICM.RationalExtension

#print axioms VasiuICM.ProjectiveLine.genericParameterMap_closedPoint_eq_origin
#print axioms VasiuICM.RationalExtension.image_eq_origin_of_original_generic_alignment
