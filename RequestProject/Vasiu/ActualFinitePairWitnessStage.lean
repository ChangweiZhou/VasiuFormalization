import RequestProject.Vasiu.ActualPairSchemeOverlap
import RequestProject.Vasiu.ActualPairRefinementCore
import RequestProject.Vasiu.ActualFiniteIncidenceCommonStage
import RequestProject.Vasiu.ActualLocalizedFinalStageFlatten

/-! Finitely many independent pair witnesses, with all incidence arrows
cofinalized at ONE literal original index. No product of all patches is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

namespace ActualPairRefinement
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
  {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀)}
  {M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁)}
  (P : ActualPairRefinement (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁)

abbrev finalIndex : Under i :=
  actualLocalizedFinalIndex R i P.common.stage P.identityIndex P.later

def commonToFinal : P.common.stage ⟶ P.finalIndex :=
  Under.homMk (P.identityIndex.hom ≫ P.later.hom) (by
    change P.common.stage.hom ≫ (P.identityIndex.hom ≫ P.later.hom) =
      (P.common.stage.hom ≫ P.identityIndex.hom) ≫ P.later.hom
    exact (Category.assoc _ _ _).symm)

def firstToFinal : M₀.finalOriginalIndex ⟶ P.finalIndex := P.common.first ≫ P.commonToFinal
def secondToFinal : M₁.finalOriginalIndex ⟶ P.finalIndex := P.common.second ≫ P.commonToFinal
end ActualPairRefinement

section PairData
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
  {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U}
  (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u)
  (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u)
  (M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀))
  (M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁))

set_option genInjectivity false in
/-- Independent common stage plus skinny literal-scheme overlap data. -/
structure ActualPairSchemeWitness where
  common : ActualLocalizedAbelianCommonStage
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁
  overlap : ActualPairSchemeOverlap
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (U := U)
    (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) h₀ h₁ M₀ M₁ common

theorem nonempty_actualPairSchemeWitness :
    Nonempty (ActualPairSchemeWitness
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (U := U)
      (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) h₀ h₁ M₀ M₁) := by
  have hD : Nonempty (ActualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁) :=
    nonempty_actualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁
  let D := Classical.choice hD
  exact ⟨⟨D, Classical.choice (nonempty_actualPairSchemeOverlap h₀ h₁ M₀ M₁ D)⟩⟩

namespace ActualPairSchemeWitness
variable {h₀ h₁ M₀ M₁}
  (W : ActualPairSchemeWitness
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (U := U)
    (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) h₀ h₁ M₀ M₁)

/-- Only D/l are packaged here. No group-model carrier or iso is retyped. -/
def refinement : ActualPairRefinement
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁ :=
  ⟨W.common, W.overlap.later⟩
end ActualPairSchemeWitness
end PairData

variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (P : Type) [Fintype P] (s : P → actualStageRing R i)
  {U : Scheme} (A : AbelianSchemeCore U)
  (uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U)
  (uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U)
  (hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b)
  (hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b)
  (M : ∀ a, ActualLocalizedAbelianModel R i (s a) (A.baseChange (uP a)))

set_option genInjectivity false in
structure ActualFinitePairWitnesses where
  pair : ∀ a b, ActualPairSchemeWitness
    (R := R) (i := i) (s₀ := s a) (s₁ := s b) (U := U) (A := A)
    (u₀ := uP a) (u₁ := uP b) (u := uPair a b)
    (hleft a b) (hright a b) (M a) (M b)

theorem nonempty_actualFinitePairWitnesses :
    Nonempty (ActualFinitePairWitnesses R i P s A uP uPair hleft hright M) := by
  classical
  exact ⟨⟨fun a b => Classical.choice
    (nonempty_actualPairSchemeWitness
      (R := R) (i := i) (s₀ := s a) (s₁ := s b) (U := U) (A := A)
      (u₀ := uP a) (u₁ := uP b) (u := uPair a b)
      (hleft a b) (hright a b) (M a) (M b))⟩⟩

namespace ActualFinitePairWitnesses
variable {R i P s A uP uPair hleft hright M}
  (W : ActualFinitePairWitnesses R i P s A uP uPair hleft hright M)

abbrev patchIndex (a : P) : Under i := (M a).finalOriginalIndex
abbrev pairIndex (ab : P × P) : Under i := (W.pair ab.1 ab.2).refinement.finalIndex

def incidenceSource : (P × P) ⊕ (P × P) → P
  | .inl ab => ab.1
  | .inr ab => ab.2

def incidenceTarget : (P × P) ⊕ (P × P) → P × P
  | .inl ab => ab
  | .inr ab => ab

def incidence : ∀ e, (patchIndex (M := M)) ((incidenceSource (P := P)) e) ⟶ W.pairIndex ((incidenceTarget (P := P)) e)
  | .inl ab => (W.pair ab.1 ab.2).refinement.firstToFinal
  | .inr ab => (W.pair ab.1 ab.2).refinement.secondToFinal

abbrev CommonStage :=
  ActualFiniteIncidenceCommonStage R i (patchIndex (M := M)) W.pairIndex
    (incidenceSource (P := P)) (incidenceTarget (P := P)) W.incidence

theorem nonempty_commonStage : Nonempty W.CommonStage :=
  nonempty_actualFiniteIncidenceCommonStage R i (patchIndex (M := M)) W.pairIndex
    (incidenceSource (P := P)) (incidenceTarget (P := P)) W.incidence

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.nonempty_actualFinitePairWitnesses
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.nonempty_commonStage

#print axioms VasiuICM.ActualStageAtlas.nonempty_actualPairSchemeWitness
