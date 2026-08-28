import RequestProject.Audit.TrivialAE3Model

/-!
# P2 `AUTˢˢ` action regression

The witness below supplies actual linear equivalences and explicit unit/multiplicative
action laws, while its compatibility equation still points to the source-indexed
action field.  It does not manufacture a group action from an arbitrary
proposition.
-/

namespace Moonenv.P2AUTssActionRegression

open VasiuICM

noncomputable def trivialAction :
    AE3AUTssLinearAction Moonenv.TrivialAE3Model.trivialAE3Source where
  linearEquiv := fun _ =>
    LinearEquiv.refl Moonenv.TrivialAE3Model.Base
      Moonenv.TrivialAE3Model.trivialAE3Source.ProjectorLie
  one_apply := by intro x; rfl
  mul_apply := by intro g h x; rfl
  compatible := by intro g x; rfl

theorem action_is_bijective (g : Moonenv.TrivialAE3Model.trivialAE3Source.AUTss) :
    Function.Bijective (trivialAction.linearEquiv g) :=
  trivialAction.linear_at g

end Moonenv.P2AUTssActionRegression
