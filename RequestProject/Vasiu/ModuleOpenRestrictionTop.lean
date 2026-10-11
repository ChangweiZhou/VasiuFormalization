import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict

/-! # Original sections as global sections on the actual open subscheme -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The top-open comparison for literal restriction, with the original sections. -/
def openRestrictionTopEquiv (M : X.Modules) (U : X.Opens) :
    Γ(M, U) ≃+ Γ((restrictFunctor U.ι).obj M, ⊤) :=
  CategoryTheory.Iso.addCommGroupIsoToAddEquiv (M.presheaf.mapIso (eqToIso U.ι_image_top).op)

/-- The comparison commutes with the original module-sheaf map. -/
theorem openRestrictionTopEquiv_naturality {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    openRestrictionTopEquiv N U (Scheme.Modules.Hom.app f U s) =
      Scheme.Modules.Hom.app ((restrictFunctor U.ι).map f) ⊤
        (openRestrictionTopEquiv M U s) := by
  exact (ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf f).naturality (eqToHom U.ι_image_top).op) s).symm

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.openRestrictionTopEquiv
#print axioms AlgebraicGeometry.Scheme.Modules.openRestrictionTopEquiv_naturality
