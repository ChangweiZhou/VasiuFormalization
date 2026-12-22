import RequestProject.Vasiu.OriginalDivisorOrderPullbackCompatibility
import RequestProject.Vasiu.OriginalDivisorOrderMapInjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual pole filtration remains injective under arbitrary base change.
This follows from its produced comparison square, not preservation of monos
by an arbitrary pullback functor. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem identityDivisorOrderMap_pullback_app_injective {m n : ℕ} (h : m ≤ n)
    (U : (A.baseChange g).carrier.Opens) :
    Function.Injective (Hom.app ((Scheme.Modules.pullback
      (CategoryTheory.Limits.pullback.fst A.hom g)).map (A.identityDivisorOrderMap h)) U) := by
  let B := A.baseChange g
  let F := Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom g inferInstance
  obtain ⟨Jm,Jn,hm,hn,hsquare⟩ := A.exists_identityDivisorOrderMap_pullback_square g h
  have hs (x : Γ(F.obj (A.identityDivisorModule m),U)) :
      Hom.app Jn.hom U (Hom.app (F.map (A.identityDivisorOrderMap h)) U x) =
      Hom.app (B.identityDivisorOrderMap h) U (Hom.app Jm.hom U x) :=
    congrArg (fun k => Hom.app k U x) hsquare
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso (Hom.app Jm.hom U)).1
  apply B.identityDivisorOrderMap_app_injective h U
  exact (hs x).symm.trans ((congrArg (Hom.app Jn.hom U) hxy).trans (hs y))

theorem identityDivisorOrderMap_pullback_mono {m n : ℕ} (h : m ≤ n) :
    Mono ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.identityDivisorOrderMap h)) :=
  moduleHom_mono_of_app_injective _ (A.identityDivisorOrderMap_pullback_app_injective g h)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_pullback_app_injective
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_pullback_mono
