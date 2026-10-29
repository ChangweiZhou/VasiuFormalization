import RequestProject.Vasiu.SectionGeometricFibreNonempty

/-! Equality of actual base morphisms identifies their pullbacks and ALL
original sections, not merely the chosen identity section. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T : Scheme.{u}} (p : X ⟶ S) {a b : T ⟶ S}

def sectionBaseChangeCongrIso (h : a = b) : pullback p a ≅ pullback p b :=
  eqToIso (congrArg (fun f => pullback p f) h)

@[reassoc] theorem sectionBaseChangeCongrIso_over (h : a = b) :
    (sectionBaseChangeCongrIso p h).hom ≫ pullback.snd p b = pullback.snd p a := by
  subst b
  simp [sectionBaseChangeCongrIso]

@[reassoc] theorem sectionBaseChangeCongrIso_section (h : a = b)
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    sectionBaseChangeLift p s hs a ≫ (sectionBaseChangeCongrIso p h).hom =
      sectionBaseChangeLift p s hs b := by
  subst b
  simp [sectionBaseChangeCongrIso]

end VasiuICM
#print axioms VasiuICM.sectionBaseChangeCongrIso_section
