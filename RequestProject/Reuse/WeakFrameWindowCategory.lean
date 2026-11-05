import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Category.Basic
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uR uP
/-- Weak windows over fixed scalar data. No nilpotence or classification is asserted. -/
structure WeakFrameWindow (R : Type uR) [CommRing R] (I : Ideal R)
    (σ : R →+* R) (δ : I →ₛₗ[σ] R) where
  carrier : Type uP
  [addStructure : AddCommGroup carrier]
  [moduleStructure : Module R carrier]
  [finiteModule : Module.Finite R carrier]
  [projectiveModule : Module.Projective R carrier]
  hodge : Submodule R carrier
  ideal_hodge : I • (⊤ : Submodule R carrier) ≤ hodge
  quotient_projective :
    letI := originalSubmoduleQuotientModule R carrier I hodge ideal_hodge
    Module.Projective (R ⧸ I) (carrier ⧸ hodge)
  divided : hodge →ₛₗ[σ] carrier
  frobenius : carrier →ₛₗ[σ] carrier
  ideal_action : ∀ (a : I) (v : carrier) (q : hodge),
    (q : carrier) = (a : R) • v → divided q = δ a • frobenius v
  divided_span : Submodule.span R (Set.range divided) = ⊤
attribute [instance] WeakFrameWindow.addStructure WeakFrameWindow.moduleStructure
  WeakFrameWindow.finiteModule WeakFrameWindow.projectiveModule
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
instance weakFrameWindowCoeSort : CoeSort (WeakFrameWindow.{uR,uP} R I σ δ) (Type uP) :=
  ⟨WeakFrameWindow.carrier⟩
structure WeakFrameWindowHom (X Y : WeakFrameWindow.{uR,uP} R I σ δ) where
  toLinearMap : X →ₗ[R] Y
  preserves_hodge : ∀ q : X.hodge, toLinearMap (q : X) ∈ Y.hodge
  frobenius_comm : ∀ v : X, toLinearMap (X.frobenius v) = Y.frobenius (toLinearMap v)
  divided_comm : ∀ q : X.hodge,
    toLinearMap (X.divided q) = Y.divided ⟨toLinearMap (q : X), preserves_hodge q⟩
@[ext] theorem weakFrameWindowHom_ext (X Y : WeakFrameWindow.{uR,uP} R I σ δ)
    (a b : WeakFrameWindowHom R I σ δ X Y) (h : a.toLinearMap = b.toLinearMap) : a = b := by
  cases a
  cases b
  cases h
  rfl
def weakFrameWindowHomId (X : WeakFrameWindow.{uR,uP} R I σ δ) :
    WeakFrameWindowHom R I σ δ X X where
  toLinearMap := LinearMap.id
  preserves_hodge q := q.property
  frobenius_comm _ := rfl
  divided_comm _ := rfl
def weakFrameWindowHomComp (X Y Z : WeakFrameWindow.{uR,uP} R I σ δ)
    (a : WeakFrameWindowHom R I σ δ X Y) (b : WeakFrameWindowHom R I σ δ Y Z) :
    WeakFrameWindowHom R I σ δ X Z where
  toLinearMap := b.toLinearMap.comp a.toLinearMap
  preserves_hodge q := b.preserves_hodge ⟨a.toLinearMap (q : X), a.preserves_hodge q⟩
  frobenius_comm v := by
    change b.toLinearMap (a.toLinearMap (X.frobenius v)) = _
    rw [a.frobenius_comm, b.frobenius_comm]
    rfl
  divided_comm q := by
    change b.toLinearMap (a.toLinearMap (X.divided q)) = _
    rw [a.divided_comm, b.divided_comm]
    rfl
instance weakFrameWindowCategory : Category (WeakFrameWindow.{uR,uP} R I σ δ) where
  Hom X Y := WeakFrameWindowHom R I σ δ X Y
  id := weakFrameWindowHomId R I σ δ
  comp a b := weakFrameWindowHomComp R I σ δ _ _ _ a b
  id_comp := by intros; apply weakFrameWindowHom_ext; rfl
  comp_id := by intros; apply weakFrameWindowHom_ext; rfl
  assoc := by intros; apply weakFrameWindowHom_ext; rfl
theorem weakFrameWindow_id_linear (X : WeakFrameWindow.{uR,uP} R I σ δ) :
    (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := rfl
theorem weakFrameWindow_comp_linear (X Y Z : WeakFrameWindow.{uR,uP} R I σ δ)
    (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).toLinearMap = b.toLinearMap.comp a.toLinearMap := rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.WeakFrameWindow
#print axioms VasiuICM.WeakFrameWindow
#check @VasiuICM.weakFrameWindowCoeSort
#print axioms VasiuICM.weakFrameWindowCoeSort
#check @VasiuICM.WeakFrameWindowHom
#print axioms VasiuICM.WeakFrameWindowHom
#check @VasiuICM.weakFrameWindowHom_ext
#print axioms VasiuICM.weakFrameWindowHom_ext
#check @VasiuICM.weakFrameWindowHomId
#print axioms VasiuICM.weakFrameWindowHomId
#check @VasiuICM.weakFrameWindowHomComp
#print axioms VasiuICM.weakFrameWindowHomComp
#check @VasiuICM.weakFrameWindowCategory
#print axioms VasiuICM.weakFrameWindowCategory
#check @VasiuICM.weakFrameWindow_id_linear
#print axioms VasiuICM.weakFrameWindow_id_linear
#check @VasiuICM.weakFrameWindow_comp_linear
#print axioms VasiuICM.weakFrameWindow_comp_linear
