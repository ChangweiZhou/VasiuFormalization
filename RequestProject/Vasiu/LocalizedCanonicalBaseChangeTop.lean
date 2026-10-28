import RequestProject.Vasiu.LocalizedFreeFlatCechFamily
import RequestProject.Vasiu.CanonicalFiniteFramedBaseChangeTop
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech

theorem canonicalBaseChange_top_bijective_of_free_flatCech
    {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (n k : ℕ) (hdata : HasFiniteFramedFlatCechAndFree A n k) (g : T ⟶ S) :
    Function.Bijective (Hom.app
      (pushforwardBaseChangeHom A.hom (CategoryTheory.Limits.pullback.snd A.hom g)
        (CategoryTheory.Limits.pullback.fst A.hom g) g CategoryTheory.Limits.pullback.condition
        (A.identityDivisorModule n)) ⊤) := by
  classical
  obtain ⟨ι,U,η,hfin,hcover,hη,h1,hQ,⟨J⟩⟩ := hdata
  letI : Finite ι := hfin
  letI : Fintype ι := Fintype.ofFinite ι
  letI := h1
  letI := hQ
  exact canonicalBaseChange_top_bijective_of_finite_framed_flat_cokernel
    A.hom g (A.identityDivisorModule n) U hcover η hη
    (fun i j => A.identityDivisor_affine_intersection (U i) (U j)) J

/-- Every input to the canonical top-map comparison is produced on this
explicit iterated open-base-changed family. No global identification is asserted. -/
theorem exists_localized_canonicalBaseChange_top_bijective
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) (n : ℕ) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ W : V.1.toScheme.affineOpens, (⟨s,hs⟩ : V.1.toScheme) ∈ W.1 ∧
        let B := (A.baseChange V.1.ι).baseChange W.1.ι
        ∀ (T : Scheme.{u}) [IsAffine T] (g : T ⟶ W.1.toScheme),
          Function.Bijective (Hom.app
            (pushforwardBaseChangeHom B.hom (CategoryTheory.Limits.pullback.snd B.hom g)
              (CategoryTheory.Limits.pullback.fst B.hom g) g CategoryTheory.Limits.pullback.condition
              (B.identityDivisorModule (n+1))) ⊤) := by
  obtain ⟨V,hs,W,hsW,hdata⟩ := A.exists_localized_free_flatCech_family s n
  letI : IsAffine W.1.toScheme := W.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange V.1.ι).hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom V.1.ι inferInstance
  letI : SmoothOfRelativeDimension 1 ((A.baseChange V.1.ι).baseChange W.1.ι).hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      (A.baseChange V.1.ι).hom W.1.ι inferInstance
  refine ⟨V,hs,W,hsW,?_⟩
  dsimp only
  intro T hT g
  exact canonicalBaseChange_top_bijective_of_free_flatCech _ (n+1) (n+1) hdata g

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_canonicalBaseChange_top_bijective
