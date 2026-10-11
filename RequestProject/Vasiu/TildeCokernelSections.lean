import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Sections of actual affine tilde cokernels

The tilde functor preserves cokernels because it is a left adjoint. Its
unit is an isomorphism, so taking global sections of these specific sheaf
cokernels recovers the actual module quotient. This is an explicit affine
comparison, not a claim that arbitrary sheaf cokernels commute with sections.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N)

/-- Actual global sections of the sheaf cokernel of a tilde map are the
literal cokernel quotient of the original module map. -/
def tildeCokernelSectionsIso :
    (moduleSpecΓFunctor (R := R)).obj (cokernel ((tilde.functor R).map f)) ≅
      ModuleCat.of R (N ⧸ LinearMap.range f.hom) :=
  ((moduleSpecΓFunctor (R := R)).mapIso (PreservesCokernel.iso (tilde.functor R) f)).symm ≪≫
    (tilde.toTildeΓNatIso.app (cokernel f)).symm ≪≫ ModuleCat.cokernelIsoRangeQuotient f

/-- The comparison sends the original sheaf-cokernel projection to the
literal quotient map, under the canonical tilde global-section unit. -/
@[reassoc]
theorem tildeCokernelSectionsIso_projection :
    (tilde.toTildeΓNatIso.app N).hom ≫
      (moduleSpecΓFunctor (R := R)).map (cokernel.π ((tilde.functor R).map f)) ≫
      (tildeCokernelSectionsIso f).hom =
        ModuleCat.ofHom (LinearMap.range f.hom).mkQ := by
  have hp : cokernel.π ((tilde.functor R).map f) ≫
      (PreservesCokernel.iso (tilde.functor R) f).inv =
        (tilde.functor R).map (cokernel.π f) := by
    rw [← PreservesCokernel.π_iso_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [tildeCokernelSectionsIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Functor.map_comp_assoc, hp]
  have hn : cokernel.π f ≫ (tilde.toTildeΓNatIso.app (cokernel f)).hom =
      (tilde.toTildeΓNatIso.app N).hom ≫
        (moduleSpecΓFunctor (R := R)).map ((tilde.functor R).map (cokernel.π f)) := by
    exact tilde.toTildeΓNatIso.hom.naturality (cokernel.π f)
  rw [← Category.assoc, ← Category.assoc, ← hn]
  simp only [Functor.id_map, Category.assoc, Iso.hom_inv_id_assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

end VasiuICM

#print axioms VasiuICM.tildeCokernelSectionsIso
#print axioms VasiuICM.tildeCokernelSectionsIso_projection
