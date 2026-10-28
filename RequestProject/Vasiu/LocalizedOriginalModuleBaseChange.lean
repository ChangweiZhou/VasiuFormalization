import RequestProject.Vasiu.LocalizedCanonicalBaseChangeIso
import RequestProject.Vasiu.CanonicalBaseChangeModuleNaturality
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!  Twice-open family comparison for the pullback of the
ORIGINAL divisor module, through actual module isomorphisms and cartesian pasting. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Actual outer cartesian square; the twice-open carrier remains explicit. -/
theorem twiceOpen_baseChange_square (V : S.Opens) (W : V.toScheme.Opens) :
    IsPullback ((A.baseChange V.ι).baseChange W.ι).hom
      (pullback.fst (A.baseChange V.ι).hom W.ι ≫ pullback.fst A.hom V.ι)
      (W.ι ≫ V.ι) A.hom :=
  ((IsPullback.of_hasPullback (A.baseChange V.ι).hom W.ι).flip).paste_vert
    (IsPullback.of_hasPullback A.hom V.ι).flip

/-- Canonical pullback-composition iso followed by two actual original divisor
isos. Their equality with any other chosen iso is neither asserted nor needed. -/
theorem exists_twiceOpen_identityDivisor_pullback_iso
    [SmoothOfRelativeDimension 1 A.hom] (V : S.Opens) (W : V.toScheme.Opens) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback
        (pullback.fst (A.baseChange V.ι).hom W.ι ≫ pullback.fst A.hom V.ι)).obj
        (A.identityDivisorModule n) ≅
      ((A.baseChange V.ι).baseChange W.ι).identityDivisorModule n) := by
  let B := A.baseChange V.ι
  let fV := pullback.fst A.hom V.ι
  let fW := pullback.fst B.hom W.ι
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom V.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom V.ι inferInstance
  obtain ⟨JV,hV⟩ := A.exists_identityDivisor_pullback_iso V.ι n
  obtain ⟨JW,hW⟩ := B.exists_identityDivisor_pullback_iso W.ι n
  exact ⟨(Scheme.Modules.pullbackComp fW fV).symm.app (A.identityDivisorModule n) ≪≫
    (Scheme.Modules.pullback fW).mapIso JV ≪≫ JW⟩

/-- Produced arbitrary-target canonical BC now applies to the actual pullback
of ORIGINAL A.L, not only to the intrinsic divisor of the changed family. -/
theorem exists_localized_originalModule_canonicalBaseChange_isIso
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) (n : ℕ) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ W : V.1.toScheme.affineOpens, (⟨s,hs⟩ : V.1.toScheme) ∈ W.1 ∧
        let C := (A.baseChange V.1.ι).baseChange W.1.ι
        let a := pullback.fst (A.baseChange V.1.ι).hom W.1.ι ≫ pullback.fst A.hom V.1.ι
        IsPullback C.hom a (W.1.ι ≫ V.1.ι) A.hom ∧
        ∀ (T : Scheme.{u}) (g : T ⟶ W.1.toScheme),
          IsIso (pushforwardBaseChangeHom C.hom (pullback.snd C.hom g)
            (pullback.fst C.hom g) g pullback.condition
            ((Scheme.Modules.pullback a).obj (A.identityDivisorModule (n+1)))) := by
  obtain ⟨V,hs,W,hsW,hC⟩ := A.exists_localized_canonicalBaseChange_isIso s n
  obtain ⟨J⟩ := A.exists_twiceOpen_identityDivisor_pullback_iso V.1 W.1 (n+1)
  refine ⟨V,hs,W,hsW,?_⟩
  dsimp only
  refine ⟨A.twiceOpen_baseChange_square V.1 W.1,?_⟩
  intro T g
  exact (pushforwardBaseChangeHom_isIso_iff_of_moduleIso _ _ _ _ pullback.condition J).mpr (hC T g)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.twiceOpen_baseChange_square
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_originalModule_canonicalBaseChange_isIso
