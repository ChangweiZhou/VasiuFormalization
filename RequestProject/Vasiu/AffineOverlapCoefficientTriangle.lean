import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Literal coefficient maps on an actual affine overlap. No choice of a
ring hom lifting the geometric overlap is required. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

@[reassoc] theorem affine_coefficientMap_triangle
    {S U T : Scheme.{u}} [IsAffine U] [IsAffine T]
    (a : U ⟶ S) (k : T ⟶ U) :
    Spec.map (CommRingCat.ofHom k.appTop.hom) ≫ (U.isoSpec.inv ≫ a) =
      T.isoSpec.inv ≫ (k ≫ a) := by
  change Spec.map k.appTop ≫ (U.isoSpec.inv ≫ a) = T.isoSpec.inv ≫ (k ≫ a)
  rw [← Category.assoc,Scheme.isoSpec_inv_naturality,Category.assoc]

theorem affine_overlap_coefficient_triangle
    {S U V T : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine T]
    (a : U ⟶ S) (b : V ⟶ S) (w : T ⟶ pullback a b) :
    Spec.map (CommRingCat.ofHom (w ≫ pullback.fst a b).appTop.hom) ≫
        (U.isoSpec.inv ≫ a) =
      Spec.map (CommRingCat.ofHom (w ≫ pullback.snd a b).appTop.hom) ≫
        (V.isoSpec.inv ≫ b) := by
  rw [affine_coefficientMap_triangle,affine_coefficientMap_triangle]
  simpa only [Category.assoc] using!
    congrArg (fun z => T.isoSpec.inv ≫ w ≫ z) (pullback.condition (f := a) (g := b))

end VasiuICM
#print axioms VasiuICM.affine_overlap_coefficient_triangle
