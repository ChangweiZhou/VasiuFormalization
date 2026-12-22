import RequestProject.Vasiu.IntrinsicBasisCyclicTranslation

/-! Literal cyclic translations preserve both actual orbit-complement opens. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [NeZero n] [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

theorem cyclicBasisTranslation_mem_cosetRange (b c : ZMod n) (x : G.carrier) :
    (G.cyclicBasisTranslation n P Q hP hQ c).hom x ∈ G.cyclicCosetRange n P Q b ↔
      x ∈ G.cyclicCosetRange n P Q b := by
  let e := G.cyclicBasisTranslation n P Q hP hQ c
  have he (a : ZMod n) (s : Spec (CommRingCat.of R)) :
      e.hom (G.cyclicCosetSection n P Q b a s) =
        G.cyclicCosetSection n P Q b (a+c) s := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun f : Spec (CommRingCat.of R) ⟶ G.carrier => f s)
      (G.cyclicBasisTranslation_on_label n P Q hP hQ a b c)
  constructor
  · intro hx
    obtain ⟨a, s, hs⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨a-c, s, ?_⟩
    apply e.hom.isOpenEmbedding.injective
    rw [he, sub_add_cancel]
    exact hs
  · intro hx
    obtain ⟨a, s, hs⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨a+c, s, ?_⟩
    rw [← he, hs]

theorem cyclicCosetComplement_translation_stable (b c : ZMod n) :
    (G.cyclicBasisTranslation n P Q hP hQ c).hom ⁻¹ᵁ
      G.cyclicCosetComplement n P Q b = G.cyclicCosetComplement n P Q b := by
  apply TopologicalSpace.Opens.ext
  ext x
  change (¬ (G.cyclicBasisTranslation n P Q hP hQ c).hom x ∈
    G.cyclicCosetRange n P Q b) ↔ ¬ x ∈ G.cyclicCosetRange n P Q b
  exact not_congr (G.cyclicBasisTranslation_mem_cosetRange n P Q hP hQ b c x)

#print axioms cyclicBasisTranslation_mem_cosetRange
#print axioms cyclicCosetComplement_translation_stable
end VasiuICM.CommGroupSchemeOver
