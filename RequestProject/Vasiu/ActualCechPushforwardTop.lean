import RequestProject.Vasiu.ActualCechH0Kernel

/-! Identify the literal Cech global-section module with native pushforward
sections, retaining the actual structure-map scalar action. This is not a
base-change or finiteness assertion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)

def pushforwardTopSectionsEquiv : baseSections p M ⊤ ≃ₗ[Γ(S,⊤)]
    Γ((Scheme.Modules.pushforward p).obj M,⊤) where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    dsimp only [baseSections] at s ⊢
    change (p.appLE ⊤ ⊤ (by simp)).hom r • (s : Γ(M,⊤)) = _
    have he : p.appLE ⊤ ⊤ (by simp) = p.appTop := p.appLE_eq_app
    rw [he]
    rfl

@[simp] theorem pushforwardTopSectionsEquiv_apply (s : baseSections p M ⊤) :
    pushforwardTopSectionsEquiv p M s = s := rfl
end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.pushforwardTopSectionsEquiv
