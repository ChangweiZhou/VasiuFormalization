import RequestProject.Vasiu.OriginalArbitraryAffineStructuralConstants
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Functors

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal structural sheaf map is an isomorphism on an arbitrary
relative-dimension-one abelian scheme. Affine structural constants are used
on a genuine basis, with sheaf stalk detection; no reducedness argument. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- Affine-basis detection for the actual structure-sheaf morphism. -/
theorem structural_app_bijective_of_affine_basis
    {X S : Scheme.{u}} (f : X ⟶ S)
    (h : ∀ V : S.affineOpens, Function.Bijective (f.app V.1)) (U : S.Opens) :
    Function.Bijective (f.app U) := by
  let G := (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf
  let α : S.sheaf ⟶ G := ⟨f.c⟩
  apply TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective α U
  intro x hx
  constructor
  · exact TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis
      S.isBasis_affineOpens (fun V hV => (h ⟨V,hV⟩).1) x
  · intro t
    obtain ⟨V,hxV,hV,s,rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis S.isBasis_affineOpens G.presheaf x t
    obtain ⟨r,hr⟩ := (h ⟨V,hV⟩).2 s
    refine ⟨S.presheaf.germ V x hxV r,?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV α.hom r).trans
      (congrArg (G.presheaf.germ V x hxV) hr)

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem app_bijective_of_arbitrary_base (U : S.Opens) :
    Function.Bijective (A.hom.app U) :=
  structural_app_bijective_of_affine_basis A.hom
    A.app_bijective_of_arbitrary_base_affineOpen U

/-- The actual presheaf map underlying O_S → f_* O_A is invertible. -/
theorem structuralSheafMap_isIso : IsIso A.hom.c := by
  haveI (U : (S.Opens)ᵒᵖ) : IsIso (A.hom.c.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (A.app_bijective_of_arbitrary_base U.unop)
  exact NatIso.isIso_of_isIso_app A.hom.c

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.structural_app_bijective_of_affine_basis
#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_arbitrary_base
#print axioms VasiuICM.AbelianSchemeCore.structuralSheafMap_isIso
