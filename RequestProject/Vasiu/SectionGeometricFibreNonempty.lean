import RequestProject.Crystalline.GroupSchemeOver

/-! A genuine section produces an actual section after every base change.
In particular every field-valued fibre of a group scheme is nonempty;
no connectedness or properness assumption is used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T : Scheme.{u}}

def sectionBaseChangeLift (p : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ p = 𝟙 S) (f : T ⟶ S) : T ⟶ pullback p f :=
  pullback.lift (f ≫ s) (𝟙 T) (by simp [Category.assoc,hs])

@[reassoc]
theorem sectionBaseChangeLift_snd (p : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ p = 𝟙 S) (f : T ⟶ S) :
    sectionBaseChangeLift p s hs f ≫ pullback.snd p f = 𝟙 T := by
  simp [sectionBaseChangeLift]

@[reassoc]
theorem sectionBaseChangeLift_fst (p : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ p = 𝟙 S) (f : T ⟶ S) :
    sectionBaseChangeLift p s hs f ≫ pullback.fst p f = f ≫ s := by
  simp [sectionBaseChangeLift]

theorem sectionBaseChange_nonempty (p : X ⟶ S) (s : S ⟶ X)
    (hs : s ≫ p = 𝟙 S) (f : T ⟶ S) [Nonempty T] :
    Nonempty (pullback p f : Scheme) :=
  Nonempty.map (sectionBaseChangeLift p s hs f) inferInstance

theorem GroupSchemeOver.fieldFibre_nonempty (G : GroupSchemeOver S)
    (K : Type u) [Field K] (f : Spec (.of K) ⟶ S) :
    Nonempty (pullback G.hom f : Scheme) :=
  sectionBaseChange_nonempty G.hom G.one G.one_hom f

theorem CommGroupSchemeOver.fieldFibre_nonempty (G : CommGroupSchemeOver S)
    (K : Type u) [Field K] (f : Spec (.of K) ⟶ S) :
    Nonempty (pullback G.hom f : Scheme) :=
  G.toGroupSchemeOver.fieldFibre_nonempty K f

end VasiuICM
#print axioms VasiuICM.sectionBaseChange_nonempty
#print axioms VasiuICM.CommGroupSchemeOver.fieldFibre_nonempty
