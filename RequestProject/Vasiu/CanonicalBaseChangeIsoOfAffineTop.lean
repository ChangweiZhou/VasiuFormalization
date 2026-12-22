import RequestProject.Vasiu.CanonicalRealizationTopTransport
import RequestProject.Vasiu.OpenPullbackHomBijective
import RequestProject.Vasiu.ModuleHomIsoOfAffineBasis

/-! Fixed-family canonical sheaf base change follows
from chosen-cartesian top bijectivity on EVERY affine target. All realization,
pasting and open comparison maps are the actual native maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)

theorem canonicalBaseChange_isIso_of_affine_top
    (hTop : ∀ (W : Scheme.{u}) [IsAffine W] (h : W ⟶ S),
      Function.Bijective (Hom.app
        (pushforwardBaseChangeHom p (pullback.snd p h) (pullback.fst p h) h
          pullback.condition M) ⊤))
    {T : Scheme.{u}} (g : T ⟶ S) :
    IsIso (pushforwardBaseChangeHom p (pullback.snd p g) (pullback.fst p g) g
      pullback.condition M) := by
  let q := pullback.snd p g
  let f := pullback.fst p g
  let β := pushforwardBaseChangeHom p q f g pullback.condition M
  apply moduleHom_isIso_of_affine_basis β
  intro V
  letI : IsAffine V.1.toScheme := V.2
  let j := V.1.ι
  let r := pullback.snd q j
  let a := pullback.fst q j
  haveI : IsOpenImmersion a := by
    dsimp [a]
    infer_instance
  have H : IsPullback r a j q := (IsPullback.of_hasPullback q j).flip
  haveI : IsIso (pushforwardBaseChangeHom q r a j pullback.condition
      ((Scheme.Modules.pullback f).obj M)) :=
    pushforwardBaseChangeHom_isIso_of_open q r a j H _
  have hiter := canonicalBaseChange_iterated_target_top_bijective p g j M
    (hTop V.1.toScheme (j ≫ g))
  rw [pushforwardBaseChangeHom_pasting] at hiter
  let α0 := Hom.app ((Scheme.Modules.pullbackComp j g).inv.app ((pushforward p).obj M)) ⊤
  let α1 := Hom.app ((Scheme.Modules.pullback j).map β) ⊤
  let α2 := Hom.app (pushforwardBaseChangeHom q r a j pullback.condition
    ((Scheme.Modules.pullback f).obj M)) ⊤
  let α3 := Hom.app ((pushforward r).map ((Scheme.Modules.pullbackComp a f).hom.app M)) ⊤
  have h0 : Function.Bijective α0 := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h2 : Function.Bijective α2 := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h3 : Function.Bijective α3 := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hc : Function.Bijective (α3 ∘ (α2 ∘ (α1 ∘ α0))) := by
    simpa only [Hom.comp_app,CategoryTheory.comp_apply,Function.comp_def] using! hiter
  have hc2 : Function.Bijective (α2 ∘ (α1 ∘ α0)) :=
    (Function.Bijective.of_comp_iff' h3 _).mp hc
  have hc1 : Function.Bijective (α1 ∘ α0) :=
    (Function.Bijective.of_comp_iff' h2 _).mp hc2
  have h1 : Function.Bijective α1 := (Function.Bijective.of_comp_iff _ h0).mp hc1
  exact (openPullback_top_bijective_iff β V.1).mp h1

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_isIso_of_affine_top
