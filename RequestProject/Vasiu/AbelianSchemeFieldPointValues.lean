import RequestProject.Vasiu.AbelianSchemeFieldFibreGlobalSections

/-! # Global functions have constant values along actual field fibres

Two field-valued sections of a proper reduced connected scheme induce the
same map on global functions. Applied to the actual fibre through a field
point of the original family, this identifies its pullback of any global
function with the pullback along the original identity over the same point.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

/-- The maps on actual global sections induced by two rational sections agree. -/
theorem properReducedConnected_section_appTop_eq
    {K : Type u} [Field K] {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] [PreconnectedSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f]
    (e₁ e₂ : Spec (CommRingCat.of K) ⟶ X)
    (he₁ : e₁ ≫ f = 𝟙 _) (he₂ : e₂ ≫ f = 𝟙 _) :
    e₁.appTop = e₂.appTop := by
  have hs : Function.Surjective f.appTop :=
    Function.Surjective.of_comp (globalSections_scalarMap_bijective f e₁ he₁).2
  have h : f.appTop ≫ e₁.appTop = f.appTop ≫ e₂.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, he₁, he₂]
  ext g
  obtain ⟨r, rfl⟩ := hs g
  exact ConcreteCategory.congr_hom h r

namespace AbelianSchemeCore

/-- A field point and the original identity over its image have the same
pullback on all actual global functions. -/
theorem fieldPoint_appTop_eq_identity
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {K : Type u} [Field K] (x : Spec (CommRingCat.of K) ⟶ A.carrier) :
    x.appTop = (x ≫ A.hom ≫ A.one).appTop := by
  let s := x ≫ A.hom
  let y : Spec (CommRingCat.of K) ⟶ pullback A.hom s :=
    pullback.lift x (𝟙 _) (by simp only [s, Category.id_comp])
  have hy : y ≫ pullback.snd A.hom s = 𝟙 _ := by
    simp only [y, pullback.lift_snd]
  letI := A.fieldFibre_isReduced s
  letI := A.fieldFibre_connectedSpace s
  have h := properReducedConnected_section_appTop_eq
    (pullback.snd A.hom s) y (A.fieldFibreIdentity s)
    hy (A.fieldFibreIdentity_snd s)
  have hyf : y ≫ pullback.fst A.hom s = x := by
    simp only [y, pullback.lift_fst]
  calc
    x.appTop = (pullback.fst A.hom s).appTop ≫ y.appTop := by
      rw [← Scheme.Hom.comp_appTop, hyf]
    _ = (pullback.fst A.hom s).appTop ≫ (A.fieldFibreIdentity s).appTop :=
      congrArg ((pullback.fst A.hom s).appTop ≫ ·) h
    _ = (x ≫ A.hom ≫ A.one).appTop := by
      rw [← Scheme.Hom.comp_appTop, A.fieldFibreIdentity_fst]
      simp only [s, Category.assoc]

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.properReducedConnected_section_appTop_eq
#print axioms VasiuICM.AbelianSchemeCore.fieldPoint_appTop_eq_identity
