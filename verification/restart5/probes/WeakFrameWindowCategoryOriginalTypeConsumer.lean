import RequestProject.Reuse.WeakFrameWindowCategory
set_option pp.universes true
open VasiuICM CategoryTheory
namespace WeakFrameWindowOriginalConsumer
universe uR uP
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
abbrev windowType : Type (max uR (uP+1)) := WeakFrameWindow.{uR,uP} R I σ δ
variable (X Y Z : WeakFrameWindow.{uR,uP} R I σ δ)
example : Type uP := X.carrier
example : AddCommGroup X.carrier := X.addStructure
example : Module R X.carrier := X.moduleStructure
example : Module.Finite R X.carrier := X.finiteModule
example : Module.Projective R X.carrier := X.projectiveModule
example : Submodule R X.carrier := X.hodge
example : I • (⊤ : Submodule R X.carrier) ≤ X.hodge := X.ideal_hodge
example : letI := originalSubmoduleQuotientModule R X.carrier I X.hodge X.ideal_hodge
    Module.Projective (R ⧸ I) (X.carrier ⧸ X.hodge) := X.quotient_projective
example : X.hodge →ₛₗ[σ] X.carrier := X.divided
example : X.carrier →ₛₗ[σ] X.carrier := X.frobenius
example : ∀ (a : I) (v : X.carrier) (q : X.hodge),
    (q:X.carrier) = (a:R) • v → X.divided q = δ a • X.frobenius v := X.ideal_action
example : Submodule.span R (Set.range X.divided) = ⊤ := X.divided_span
example : CoeSort (WeakFrameWindow.{uR,uP} R I σ δ) (Type uP) := weakFrameWindowCoeSort R I σ δ
abbrev homType : Type uP := WeakFrameWindowHom.{uR,uP} R I σ δ X Y
variable (a b : WeakFrameWindowHom R I σ δ X Y)
example : X →ₗ[R] Y := a.toLinearMap
example : ∀ q : X.hodge, a.toLinearMap (q:X) ∈ Y.hodge := a.preserves_hodge
example : ∀ v : X, a.toLinearMap (X.frobenius v) = Y.frobenius (a.toLinearMap v) := a.frobenius_comm
example : ∀ q : X.hodge, a.toLinearMap (X.divided q) =
    Y.divided ⟨a.toLinearMap (q:X), a.preserves_hodge q⟩ := a.divided_comm
example (h : a.toLinearMap = b.toLinearMap) : a = b := weakFrameWindowHom_ext R I σ δ X Y a b h
example : WeakFrameWindowHom R I σ δ X X := weakFrameWindowHomId R I σ δ X
example (b : WeakFrameWindowHom R I σ δ Y Z) : WeakFrameWindowHom R I σ δ X Z :=
  weakFrameWindowHomComp R I σ δ X Y Z a b
example : Category (WeakFrameWindow.{uR,uP} R I σ δ) := weakFrameWindowCategory R I σ δ
example : (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := weakFrameWindow_id_linear R I σ δ X
example (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).toLinearMap = b.toLinearMap.comp a.toLinearMap := weakFrameWindow_comp_linear R I σ δ X Y Z a b

/-- Every original dependent object field constructs the accepted object without an extra premise. -/
def consume_window_constructor (P : Type uP) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P]
    (Q : Submodule R P) (hIP : I • (⊤ : Submodule R P) ≤ Q)
    (hproj : letI := originalSubmoduleQuotientModule R P I Q hIP
      Module.Projective (R ⧸ I) (P ⧸ Q))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:R) • v → D q = δ a • F v)
    (hD : Submodule.span R (Set.range D) = ⊤) :
    WeakFrameWindow.{uR,uP} R I σ δ :=
  { carrier := P
    addStructure := inferInstance
    moduleStructure := inferInstance
    finiteModule := inferInstance
    projectiveModule := inferInstance
    hodge := Q
    ideal_hodge := hIP
    quotient_projective := hproj
    divided := D
    frobenius := F
    ideal_action := hact
    divided_span := hD }
/-- Every original dependent morphism field constructs the accepted morphism. -/
def consume_hom_constructor (a : X →ₗ[R] Y)
    (ha : ∀ q : X.hodge, a (q:X) ∈ Y.hodge)
    (haF : ∀ v : X, a (X.frobenius v) = Y.frobenius (a v))
    (haD : ∀ q : X.hodge, a (X.divided q) = Y.divided ⟨a (q:X), ha q⟩) :
    WeakFrameWindowHom R I σ δ X Y :=
  { toLinearMap := a
    preserves_hodge := ha
    frobenius_comm := haF
    divided_comm := haD }
end WeakFrameWindowOriginalConsumer
