import Mathlib.AlgebraicGeometry.Pullbacks
--  Exact direct/iterated cartesian realization,
-- including actual module transport. No equality of carrier schemes assumed.
import RequestProject.Vasiu.CanonicalOpenBaseChange
import RequestProject.Vasiu.CanonicalBaseChangePasting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S T W : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (j : W ⟶ T)

def iteratedTargetPullbackIso :
    pullback (pullback.snd p g) j ≅ pullback p (j ≫ g) :=
  pullbackLeftPullbackSndIso p g j

@[reassoc (attr := simp)]
theorem iteratedTargetPullbackIso_hom_fst :
    (iteratedTargetPullbackIso p g j).hom ≫ pullback.fst p (j ≫ g) =
      pullback.fst (pullback.snd p g) j ≫ pullback.fst p g :=
  pullbackLeftPullbackSndIso_hom_fst p g j

@[reassoc (attr := simp)]
theorem iteratedTargetPullbackIso_hom_snd :
    (iteratedTargetPullbackIso p g j).hom ≫ pullback.snd p (j ≫ g) =
      pullback.snd (pullback.snd p g) j :=
  pullbackLeftPullbackSndIso_hom_snd p g j

/-- The realization change itself is a genuine cartesian square over id_W. -/
theorem iteratedTargetPullbackIso_square :
    IsPullback (pullback.snd (pullback.snd p g) j)
      (iteratedTargetPullbackIso p g j).hom (𝟙 W) (pullback.snd p (j ≫ g)) := by
  apply IsPullback.of_vert_isIso
  exact ⟨by simp only [Category.comp_id,iteratedTargetPullbackIso_hom_snd]⟩

/-- Pullback of the direct actual module along the realization iso is the
iterated composite pullback, through the true projection identity. -/
def iteratedTargetPullbackModuleIso (M : X.Modules) :
    (Scheme.Modules.pullback (iteratedTargetPullbackIso p g j).hom).obj
        ((Scheme.Modules.pullback (pullback.fst p (j ≫ g))).obj M) ≅
      (Scheme.Modules.pullback
        (pullback.fst (pullback.snd p g) j ≫ pullback.fst p g)).obj M :=
  (Scheme.Modules.pullbackComp (iteratedTargetPullbackIso p g j).hom
      (pullback.fst p (j ≫ g))).app M ≪≫
    eqToIso (congrArg (fun k => (Scheme.Modules.pullback k).obj M)
      (iteratedTargetPullbackIso_hom_fst p g j))

/-- Canonical module direct-image transport. Both the source's identity
pullback and the realization map are actual isomorphisms, not object equalities. -/
def iteratedTargetPushforwardModuleIso (M : X.Modules) :
    (Scheme.Modules.pushforward (pullback.snd p (j ≫ g))).obj
        ((Scheme.Modules.pullback (pullback.fst p (j ≫ g))).obj M) ≅
      (Scheme.Modules.pushforward (pullback.snd (pullback.snd p g) j)).obj
        ((Scheme.Modules.pullback
          (pullback.fst (pullback.snd p g) j ≫ pullback.fst p g)).obj M) :=
  (Scheme.Modules.pullbackId W).symm.app _ ≪≫
    canonicalOpenBaseChangeIso (pullback.snd p (j ≫ g))
      (pullback.snd (pullback.snd p g) j) (iteratedTargetPullbackIso p g j).hom
      (𝟙 W) (iteratedTargetPullbackIso_square p g j) _ ≪≫
    (Scheme.Modules.pushforward (pullback.snd (pullback.snd p g) j)).mapIso
      (iteratedTargetPullbackModuleIso p g j M)

end VasiuICM

#print axioms VasiuICM.iteratedTargetPushforwardModuleIso
