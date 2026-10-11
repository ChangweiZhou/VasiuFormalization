import RequestProject.Vasiu.GlobalSectionsConnectedSpectrum
import RequestProject.Vasiu.ConnectedAlgebraConstants

/-! # Actual global functions of a proper reduced connected pointed scheme

Properness makes each global function integral over the ground field.
Connectedness descends to the spectrum of global sections. The reduced
integral-algebra theorem then identifies a function with its value at the
given rational section. No irreducibility hypothesis is required.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

/-- Every actual global function is the constant given by its value at the
rational section. -/
theorem globalSections_eq_section_value
    {K : Type u} [Field K] {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] [PreconnectedSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f]
    (e : Spec (CommRingCat.of K) ⟶ X) (he : e ≫ f = 𝟙 _)
    (g : Γ(X, ⊤)) :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop)
      ((e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) g) = g := by
  let F : CommRingCat.of K ⟶ Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let E : Γ(X, ⊤) ⟶ CommRingCat.of K :=
    e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom
  have hFE : F ≫ E = 𝟙 _ := by
    dsimp [F, E]
    rw [Category.assoc, ← Category.assoc f.appTop,
      ← Scheme.Hom.comp_appTop, he]
    simp
  letI : Algebra K Γ(X, ⊤) := F.hom.toAlgebra
  let eval : Γ(X, ⊤) →ₐ[K] K :=
    { E.hom with
      commutes' := fun k => ConcreteCategory.congr_hom hFE k }
  letI : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  letI : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    globalSections_preconnectedSpectrum X
  have hIntegral : F.hom.IsIntegral := globalSections_scalarMap_integral K f
  exact algebraMap_eval_eq_of_integral_reduced_preconnected
    K Γ(X, ⊤) eval (hIntegral g)

/-- The original scalar map identifies the ground field with all global
sections of a proper reduced connected pointed scheme. -/
theorem globalSections_scalarMap_bijective
    {K : Type u} [Field K] {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] [PreconnectedSpace X]
    (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f]
    (e : Spec (CommRingCat.of K) ⟶ X) (he : e ≫ f = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) := by
  let F := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  have hFE : F ≫ e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 _ := by
    dsimp [F]
    rw [Category.assoc, ← Category.assoc f.appTop,
      ← Scheme.Hom.comp_appTop, he]
    simp
  refine ⟨(show Function.LeftInverse
      (e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) F from
      fun k => ConcreteCategory.congr_hom hFE k).injective, ?_⟩
  intro g
  exact ⟨(e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) g,
    globalSections_eq_section_value f e he g⟩

end VasiuICM

#print axioms VasiuICM.globalSections_eq_section_value
#print axioms VasiuICM.globalSections_scalarMap_bijective
