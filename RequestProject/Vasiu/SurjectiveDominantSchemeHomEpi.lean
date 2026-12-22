import RequestProject.Vasiu.SchemeDominance
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Point-surjectivity plus schematic dominance and
quasi-compactness imply categorical epimorphy, for arbitrary scheme targets.
The proof cancels maps on EVERY open, not individual stalk maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM
universe u

 theorem surjectiveDominantSchemeHom_hom_ext
    {X Y Z : Scheme.{u}} (q : X ⟶ Y)
    [Surjective q] [QuasiCompact q] [IsSchemeTheoreticallyDominant q]
    (f g : Y ⟶ Z) (h : q ≫ f = q ≫ g) : f = g := by
  have hb : f.base = g.base := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x, rfl⟩ := (inferInstance : Surjective q).surj y
    simpa only [Scheme.Hom.comp_apply] using! congrArg (fun k : X ⟶ Z => k x) h
  apply Scheme.Hom.ext hb
  intro U
  letI : Mono (q.app (g ⁻¹ᵁ U)) :=
    ConcreteCategory.mono_of_injective _ (q.app_injective (g ⁻¹ᵁ U))
  apply (cancel_mono (q.app (g ⁻¹ᵁ U))).mp
  rw [Category.assoc, q.naturality, ← Category.assoc]
  have hc := Scheme.Hom.congr_app h.symm U
  simpa only [Scheme.Hom.comp_app, Category.assoc] using! hc.symm

 theorem surjectiveDominantSchemeHom_epi
    {X Y : Scheme.{u}} (q : X ⟶ Y)
    [Surjective q] [QuasiCompact q] [IsSchemeTheoreticallyDominant q] : Epi q := by
  constructor
  intro Z f g h
  exact surjectiveDominantSchemeHom_hom_ext q f g h

 theorem injectiveSurjectiveSpecMap_epi
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : Function.Injective φ)
    [Surjective (Spec.map φ)] : Epi (Spec.map φ) := by
  letI : IsSchemeTheoreticallyDominant (Spec.map φ) :=
    schemeTheoreticallyDominant_Spec_map φ hφ
  exact surjectiveDominantSchemeHom_epi (Spec.map φ)

 theorem injectiveSurjectiveSpecMap_hom_ext
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : Function.Injective φ)
    [Surjective (Spec.map φ)] {Z : Scheme.{u}}
    (f g : Spec A ⟶ Z) (h : Spec.map φ ≫ f = Spec.map φ ≫ g) : f = g := by
  letI := injectiveSurjectiveSpecMap_epi φ hφ
  exact (cancel_epi (Spec.map φ)).mp h

end VasiuICM
#print axioms VasiuICM.surjectiveDominantSchemeHom_epi
#print axioms VasiuICM.injectiveSurjectiveSpecMap_hom_ext
