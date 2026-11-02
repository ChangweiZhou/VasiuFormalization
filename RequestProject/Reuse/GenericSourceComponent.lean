import RequestProject.Vasiu.ActualLocalizedRefinedGeometry

/-! Only the missing inverse projection certificates are added. The source
component is the existing localizedRefinedModelFullIso, without a new carrier. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {O F K A : Scheme} (a : A ⟶ O) (nu : F ⟶ O)
  (ka : K ⟶ F) (u : K ⟶ O) (h : ka ≫ nu = u)

theorem localizedRefinedModelFullIso_inv_snd :
    (localizedRefinedModelFullIso a nu ka u h).inv ≫
      pullback.snd (pullback.snd a nu) ka = pullback.snd a u :=
  ((localizedRefinedModelFullIso a nu ka u h).inv_comp_eq).mpr
    (localizedRefinedModelFullIso_hom_snd a nu ka u h).symm

theorem localizedRefinedModelFullIso_inv_fst_fst :
    (localizedRefinedModelFullIso a nu ka u h).inv ≫
      (pullback.fst (pullback.snd a nu) ka ≫ pullback.fst a nu) = pullback.fst a u :=
  ((localizedRefinedModelFullIso a nu ka u h).inv_comp_eq).mpr
    (localizedRefinedModelFullIso_hom_fst a nu ka u h).symm

end VasiuICM
