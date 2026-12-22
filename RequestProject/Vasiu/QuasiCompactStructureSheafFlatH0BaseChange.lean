import RequestProject.Vasiu.FiniteFramedFlatH0BaseChange
import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! Honest flat H0 base change for the structure module of the original
quasicompact separated scheme. A finite affine cover and its unit frames
are produced. This does not compare with nonflat closed fibres, nor prove
adic/formal effectivity. The output retains the literal baseSections actions. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]

theorem exists_qc_separated_affine_cover
    (p : X ⟶ S) [QuasiCompact p] [IsSeparated p] :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧ ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1) := by
  classical
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨s,hs,hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).mp
      (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  letI : Fintype s := hs.fintype
  refine ⟨s,inferInstance,fun i => i.1,?_,?_⟩
  · apply le_antisymm le_top
    intro x hx
    have hx' : x ∈ (⨆ i ∈ s, (i : X.Opens)) := by rw [← hcover]; trivial
    obtain ⟨i,hi,hxi⟩ : ∃ i : X.affineOpens, ∃ _ : i ∈ s, x ∈ i.1 := by
      simpa only [Opens.mem_iSup] using! hx'
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hxi⟩
  · intro i j
    letI : IsAffine i.1.1.toScheme := i.1.2
    letI : IsAffineHom (i.1.1.ι ≫ p) := inferInstance
    letI : IsAffineHom i.1.1.ι := IsAffineHom.of_comp i.1.1.ι p
    have h := (j.1.2.preimage i.1.1.ι).image_of_isOpenImmersion i.1.1.ι
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] using h

theorem structureModule_flat_H0_baseChange
    (p : X ⟶ S) [QuasiCompact p] [IsSeparated p] (g : T ⟶ S) :
    let q := pullback.snd p g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.Flat Γ(S,⊤) Γ(T,⊤) →
      Nonempty (Γ(T,⊤) ⊗[Γ(S,⊤)]
        baseSections p (SheafOfModules.unit X.ringCatSheaf) ⊤
          ≃ₗ[Γ(T,⊤)] baseSections q
            (SheafOfModules.unit (pullback p g).ringCatSheaf) ⊤) := by
  dsimp only
  intro hflat
  obtain ⟨ι,hι,U,hcov,haff⟩ := exists_qc_separated_affine_cover p
  letI : Fintype ι := hι
  obtain ⟨E,hE⟩ := exists_finite_framed_flat_H0_baseChange p g
    (SheafOfModules.unit X.ringCatSheaf) U hcov
    (fun i => unitSection (U i).1) (fun i => isFrameOn_unitSection (U i).1) haff hflat
  exact ⟨E.trans (moduleIsoBaseSectionsEquiv (pullback.snd p g)
    (pullbackUnitIso (pullback.fst p g)) ⊤)⟩

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_qc_separated_affine_cover
#print axioms VasiuICM.ActualCech.structureModule_flat_H0_baseChange
