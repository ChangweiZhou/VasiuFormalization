import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Actual residue-field maps at a section point. No perfectness assumption,
residue-field identification, or separability premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem residueFieldMap_isIso_of_section
    {S X : Scheme.{u}} (p : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ p = 𝟙 S) (s : S) : IsIso (p.residueFieldMap (e s)) := by
  have hpoint : (e ≫ p) s = s := by
    simpa using! congrArg (fun f : S ⟶ S => f s) he
  have hmap : (e ≫ p).residueFieldMap s = (S.residueFieldCongr hpoint).hom := by
    simpa only [Scheme.residueFieldMap_id, Category.comp_id] using!
      (Scheme.Hom.residueFieldMap_congr he s)
  letI : IsIso ((e ≫ p).residueFieldMap s) := by
    rw [hmap]
    exact (S.residueFieldCongr hpoint).isIso_hom
  have hb := ConcreteCategory.bijective_of_isIso ((e ≫ p).residueFieldMap s)
  rw [Scheme.residueFieldMap_comp] at hb
  have hsurj : Function.Surjective
      ((e.residueFieldMap s).hom ∘ (p.residueFieldMap (e s)).hom) := hb.2
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨(p.residueFieldMap (e s)).hom.injective,
    hsurj.of_comp_left (e.residueFieldMap s).hom.injective⟩

theorem residueFieldMap_isIso_of_over_section
    {S X Y : Scheme.{u}} (p : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ p = 𝟙 S) (g : X ⟶ Y) (q : Y ⟶ S)
    (hg : g ≫ q = p) (s : S) : IsIso (g.residueFieldMap (e s)) := by
  letI : IsIso (p.residueFieldMap (e s)) := residueFieldMap_isIso_of_section p e he s
  letI : IsIso ((g ≫ q).residueFieldMap (e s)) := by
    rw [Scheme.Hom.residueFieldMap_congr hg (e s)]
    infer_instance
  have hb := ConcreteCategory.bijective_of_isIso ((g ≫ q).residueFieldMap (e s))
  rw [Scheme.residueFieldMap_comp] at hb
  have hsurj : Function.Surjective
      ((g.residueFieldMap (e s)).hom ∘ (q.residueFieldMap (g (e s))).hom) := hb.2
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨(g.residueFieldMap (e s)).hom.injective, hsurj.of_comp⟩

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.residueFieldMap_isIso_of_section
#print axioms VasiuICM.RationalExtension.residueFieldMap_isIso_of_over_section
