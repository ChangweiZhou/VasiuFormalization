import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsFinite
import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual closed immersions into polynomial projective space inherit finite
global sections through their canonical scheme-theoretic image isomorphism.
The structural scalar action is retained explicitly, not transported silently. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}}

theorem projectiveClosedImmersionGlobalSections_finite
    (p : X ⟶ Spec (.of R))
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin N) R))
    [IsClosedImmersion i]
    (hi : i ≫ polynomialProjectiveStructure N R = p) (hN : 0 < N) :
    letI := p.sectionsAlgebra ⊤
    Module.Finite R Γ(X,⊤) := by
  let q := i.ker.subschemeι ≫ polynomialProjectiveStructure N R
  letI := p.sectionsAlgebra ⊤
  letI := q.sectionsAlgebra ⊤
  letI : Module.Finite R Γ(i.ker.subscheme,⊤) :=
    projectiveIdealGlobalSections_finite N R i.ker hN
  have hq : i.toImage ≫ q = p := by
    change i.toImage ≫ (i.imageι ≫ polynomialProjectiveStructure N R) = p
    rw [← Category.assoc,i.toImage_imageι,hi]
  let f := affineStructuralSectionMap p q i.toImage hq
  have hsurj : Function.Surjective f := by
    change Function.Surjective i.toImage.appTop.hom
    letI : IsIso i.toImage.appTop := by
      change IsIso (Scheme.Γ.map i.toImage.op)
      infer_instance
    exact (asIso i.toImage.appTop).commRingCatIsoToRingEquiv.surjective
  exact Module.Finite.of_surjective f.toLinearMap hsurj

end VasiuICM
#print axioms VasiuICM.projectiveClosedImmersionGlobalSections_finite
