import RequestProject.Vasiu.FiniteCoefficientRingColimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! The ACTUAL scheme Spec R is the inverse limit of the finite coefficient
Specs. Native Spec preserves this limit; no limit or qcqs premise is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable (D R : Type u) [CommRing D] [CommRing R] [Algebra D R]

def finiteCoefficientSpecDiagram : (FiniteCoefficientIndex D R)ᵒᵖ ⥤ Scheme.{u} :=
  (finiteCoefficientRingDiagram D R).op ⋙ Scheme.Spec

def finiteCoefficientSpecCone : Cone (finiteCoefficientSpecDiagram D R) :=
  Scheme.Spec.mapCone (finiteCoefficientRingCocone D R).op

def finiteCoefficientSpecConeIsLimit : IsLimit (finiteCoefficientSpecCone D R) :=
  isLimitOfPreserves Scheme.Spec (finiteCoefficientRingCoconeIsColimit D R).op

@[simp] theorem finiteCoefficientSpecCone_pt :
    (finiteCoefficientSpecCone D R).pt = Spec (CommRingCat.of R) := rfl

theorem finiteCoefficientSpecCone_projection (E : FiniteCoefficientIndex D R) :
    (finiteCoefficientSpecCone D R).π.app (op E) =
      Spec.map (CommRingCat.ofHom E.1.val.toRingHom) := rfl

instance finiteCoefficientSpecDiagram_affine (E : (FiniteCoefficientIndex D R)ᵒᵖ) :
    IsAffine ((finiteCoefficientSpecDiagram D R).obj E) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of E.unop.1)))

instance finiteCoefficientSpecDiagram_affineHom {E F : (FiniteCoefficientIndex D R)ᵒᵖ}
    (h : E ⟶ F) : IsAffineHom ((finiteCoefficientSpecDiagram D R).map h) := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom
    (Subalgebra.inclusion (leOfHom h.unop)).toRingHom))
  infer_instance

end VasiuICM
#print axioms VasiuICM.finiteCoefficientSpecConeIsLimit
#print axioms VasiuICM.finiteCoefficientSpecCone_projection
