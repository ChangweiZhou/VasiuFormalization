import RequestProject.Vasiu.SectionResidueFieldIso
import Mathlib.FieldTheory.Separable

/-! Residue separability at an actual section point, produced from the
literal over-base equation. No perfection or residue identification input. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace VasiuICM.RationalExtension

theorem residueFieldMap_isSeparable_of_over_section
    {S X Y : Scheme.{u}} (p : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ p = 𝟙 S) (g : X ⟶ Y) (q : Y ⟶ S)
    (hg : g ≫ q = p) (s : S) :
    letI : Algebra (Y.presheaf.stalk (g (e s))) (X.presheaf.stalk (e s)) :=
      (g.stalkMap (e s)).hom.toAlgebra
    letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g (e s))) (X.presheaf.stalk (e s))) :=
      inferInstanceAs (IsLocalHom (g.stalkMap (e s)).hom)
    Algebra.IsSeparable (ResidueField (Y.presheaf.stalk (g (e s))))
      (ResidueField (X.presheaf.stalk (e s))) := by
  letI : Algebra (Y.presheaf.stalk (g (e s))) (X.presheaf.stalk (e s)) :=
    (g.stalkMap (e s)).hom.toAlgebra
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g (e s))) (X.presheaf.stalk (e s))) :=
    inferInstanceAs (IsLocalHom (g.stalkMap (e s)).hom)
  letI : IsIso (g.residueFieldMap (e s)) :=
    residueFieldMap_isIso_of_over_section p e he g q hg s
  have hsurj := (ConcreteCategory.bijective_of_isIso (g.residueFieldMap (e s))).2
  change Function.Surjective
    (algebraMap (ResidueField (Y.presheaf.stalk (g (e s))))
      (ResidueField (X.presheaf.stalk (e s)))) at hsurj
  constructor
  intro x
  obtain ⟨a, rfl⟩ := hsurj x
  exact isSeparable_algebraMap a

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.residueFieldMap_isSeparable_of_over_section
