import RequestProject.Vasiu.OriginalPositiveLocallyNoetherianBaseChange
import RequestProject.Vasiu.OriginalDivisorSupportPushforwardTop

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original-family positive divisor base change,
with the canonical morphism, effective unit and pure-section readback retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Arbitrary-target relative comparison for the ACTUAL original divisor on
A.baseChange g. The comparison map is canonical BC followed by the produced
actual divisor iso; no abstract isomorphism is substituted for that map. -/
theorem exists_identityDivisor_positive_relative_comparison_of_locallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) {T : Scheme.{u}} (g : T ⟶ S) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    let M := A.identityDivisorModule (n+1)
    let F := (pushforward A.hom).obj M
    ∃ J : (Scheme.Modules.pullback f).obj M ≅ B.identityDivisorModule (n+1),
      Hom.app J.hom ⊤
        (Hom.app (pullbackEffectiveMap f M (A.unitToIdentityDivisor (n+1))) ⊤
          (1 : Γ(B.carrier,⊤))) =
        Hom.app (B.unitToIdentityDivisor (n+1)) ⊤ (1 : Γ(B.carrier,⊤)) ∧
      ∃ E : (Scheme.Modules.pullback g).obj F ≅
          (pushforward B.hom).obj (B.identityDivisorModule (n+1)),
        E.hom = pushforwardBaseChangeHom A.hom B.hom f g
          CategoryTheory.Limits.pullback.condition M ≫ (pushforward B.hom).map J.hom ∧
        ∀ (d : Γ(T,⊤)) (s : Γ(F,⊤)),
          Hom.app E.hom ⊤
            (d • (show Γ((Scheme.Modules.pullback g).obj F,⊤) from
              pullbackLocalSection g (L := F) (U := ⊤) s)) =
            B.hom.appTop.hom d • Hom.app J.hom ⊤
              (show Γ((Scheme.Modules.pullback f).obj M,⊤) from
                pullbackLocalSection f (L := M) (U := ⊤) (s : Γ(M,⊤))) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let M := A.identityDivisorModule (n+1)
  let F := (pushforward A.hom).obj M
  let β := pushforwardBaseChangeHom A.hom B.hom f g CategoryTheory.Limits.pullback.condition M
  letI : IsIso β := A.identityDivisor_positive_canonicalBaseChange_isIso_of_locallyNoetherian n g
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g (n+1)
  let E : (Scheme.Modules.pullback g).obj F ≅
      (pushforward B.hom).obj (B.identityDivisorModule (n+1)) :=
    asIso β ≪≫ (pushforward B.hom).mapIso J
  refine ⟨J,hJ,E,rfl,?_⟩
  intro d s
  change Hom.app J.hom ⊤ (Hom.app β ⊤
    (d • (show Γ((Scheme.Modules.pullback g).obj F,⊤) from
      pullbackLocalSection g (L := F) (U := ⊤) s))) = _
  rw [pushforwardBaseChangeHom_top,Hom.app_smul]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_relative_comparison_of_locallyNoetherian
