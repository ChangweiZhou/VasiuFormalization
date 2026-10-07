import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange
import RequestProject.Vasiu.WeierstrassCubicIntegral
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometric integrality and connectedness of the actual Weierstrass cubic

Every change of coefficients from an arbitrary commutative ring to a field gives
the actual projective cubic over that field. The coefficient-change pullback
theorem identifies this integral cubic with every candidate geometric fibre.
Its irreducibility then supplies geometric connectedness.

These statements concern geometric fibres and impose no domain, discriminant,
smoothness, flatness, or Noetherian hypothesis on the coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The structure morphism of the actual projective Weierstrass cubic is
geometrically integral over any commutative coefficient ring. -/
theorem structureMorphism_geometricallyIntegral :
    AlgebraicGeometry.GeometricallyIntegral (structureMorphism W) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  letI : AlgebraicGeometry.IsIntegral (projectiveScheme (W.map (algebraMap A K))) :=
    projectiveScheme_isIntegral (W.map (algebraMap A K))
  let hW := projectiveCoefficient_isPullback W (algebraMap A K)
  exact AlgebraicGeometry.IsIntegral.of_isIso
    (hW.isoPullback ≪≫ h.isoPullback.symm).hom

/-- Every geometric fibre of the actual projective Weierstrass cubic is connected. -/
theorem structureMorphism_geometricallyConnected :
    AlgebraicGeometry.geometrically
      (fun X : AlgebraicGeometry.Scheme.{u} => ConnectedSpace X)
      (structureMorphism W) := by
  letI : AlgebraicGeometry.GeometricallyIntegral (structureMorphism W) :=
    structureMorphism_geometricallyIntegral W
  intro K _ y Y fst snd h
  letI : AlgebraicGeometry.IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral y fst snd h
  exact IrreducibleSpace.connectedSpace Y

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.structureMorphism_geometricallyIntegral
#print axioms VasiuICM.WeierstrassCubic.structureMorphism_geometricallyConnected
