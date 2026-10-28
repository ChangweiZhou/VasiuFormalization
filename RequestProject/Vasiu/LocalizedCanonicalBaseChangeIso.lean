import RequestProject.Vasiu.LocalizedCanonicalBaseChangeTop
import RequestProject.Vasiu.CanonicalBaseChangeIsoOfAffineTop
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- All hypotheses for arbitrary-target canonical SHEAF base change are produced
on the explicit twice-open-restricted family. No original-carrier equality is used. -/
theorem exists_localized_canonicalBaseChange_isIso
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) (n : ℕ) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ W : V.1.toScheme.affineOpens, (⟨s,hs⟩ : V.1.toScheme) ∈ W.1 ∧
        let B := (A.baseChange V.1.ι).baseChange W.1.ι
        ∀ (T : Scheme.{u}) (g : T ⟶ W.1.toScheme),
          IsIso (pushforwardBaseChangeHom B.hom (CategoryTheory.Limits.pullback.snd B.hom g)
            (CategoryTheory.Limits.pullback.fst B.hom g) g CategoryTheory.Limits.pullback.condition
            (B.identityDivisorModule (n+1))) := by
  obtain ⟨V,hs,W,hsW,hTop⟩ := A.exists_localized_canonicalBaseChange_top_bijective s n
  refine ⟨V,hs,W,hsW,?_⟩
  dsimp only
  intro T g
  exact canonicalBaseChange_isIso_of_affine_top _ _ hTop g

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_canonicalBaseChange_isIso
