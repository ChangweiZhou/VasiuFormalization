import RequestProject.Vasiu.ActualLocalizedTripleCompatibility
import Mathlib.AlgebraicGeometry.Spec

/- Literal triple scalar/source data for finite-pair
cocycle assembly. No cocycle or gluing hypothesis is supplied. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualTripleSource
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (P : Type) (s : P → actualStageRing R i)

abbrev fullTripleRing (a b c : P) := actualLocalizedFullRing R i ((s a*s b)*s c)
abbrev stageTripleRing (j : Under i) (a b c : P) := actualLocalizedStageRing R i ((s a*s b)*s c) j

def fullPair12 (a b c : P) :
    Spec (.of (fullTripleRing R i P s a b c)) ⟶
      Spec (.of (actualLocalizedFullRing R i (s a*s b))) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i (s a) (s b) (s c)))

def stagePair12 (j : Under i) (a b c : P) :
    Spec (.of (stageTripleRing R i P s j a b c)) ⟶
      Spec (.of (actualLocalizedStageRing R i (s a*s b) j)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i (s a) (s b) (s c) j))

theorem pair12_full_square (j : Under i) (a b c : P) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s a*s b)*s c) j)) ≫
      stagePair12 R i P s j a b c =
    fullPair12 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s a*s b) j)) := by
  dsimp only [stagePair12,fullPair12]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedPair12ToTriple_full R i (s a) (s b) (s c) j

def fullPair13 (a b c : P) :
    Spec (.of (fullTripleRing R i P s a b c)) ⟶
      Spec (.of (actualLocalizedFullRing R i (s a*s c))) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i (s a) (s b) (s c)))

def stagePair13 (j : Under i) (a b c : P) :
    Spec (.of (stageTripleRing R i P s j a b c)) ⟶
      Spec (.of (actualLocalizedStageRing R i (s a*s c) j)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i (s a) (s b) (s c) j))

theorem pair13_full_square (j : Under i) (a b c : P) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s a*s b)*s c) j)) ≫
      stagePair13 R i P s j a b c =
    fullPair13 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s a*s c) j)) := by
  dsimp only [stagePair13,fullPair13]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedPair13ToTriple_full R i (s a) (s b) (s c) j

def fullPair23 (a b c : P) :
    Spec (.of (fullTripleRing R i P s a b c)) ⟶
      Spec (.of (actualLocalizedFullRing R i (s b*s c))) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullPair23ToTriple R i (s a) (s b) (s c)))

def stagePair23 (j : Under i) (a b c : P) :
    Spec (.of (stageTripleRing R i P s j a b c)) ⟶
      Spec (.of (actualLocalizedStageRing R i (s b*s c) j)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStagePair23ToTriple R i (s a) (s b) (s c) j))

theorem pair23_full_square (j : Under i) (a b c : P) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s a*s b)*s c) j)) ≫
      stagePair23 R i P s j a b c =
    fullPair23 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s b*s c) j)) := by
  dsimp only [stagePair23,fullPair23]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedPair23ToTriple_full R i (s a) (s b) (s c) j

theorem full_first_routes (a b c : P) :
    fullPair12 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) =
    fullPair13 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s c))) := by
  dsimp only [fullPair12,fullPair13]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedFullTriple_first_routes R i (s a) (s b) (s c)

theorem full_second_routes (a b c : P) :
    fullPair12 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) =
    fullPair23 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s c))) := by
  dsimp only [fullPair12,fullPair23]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedFullTriple_second_routes R i (s a) (s b) (s c)

theorem full_third_routes (a b c : P) :
    fullPair13 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s c))) =
    fullPair23 R i P s a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s b) (s c))) := by
  dsimp only [fullPair13,fullPair23]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedFullTriple_third_routes R i (s a) (s b) (s c)

theorem stage_first_routes (j : Under i) (a b c : P) :
    stagePair12 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s a) (s b) j)) =
    stagePair13 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s a) (s c) j)) := by
  dsimp only [stagePair12,stagePair13]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedStageTriple_first_routes R i (s a) (s b) (s c) j

theorem stage_second_routes (j : Under i) (a b c : P) :
    stagePair12 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s b) j)) =
    stagePair23 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s b) (s c) j)) := by
  dsimp only [stagePair12,stagePair23]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedStageTriple_second_routes R i (s a) (s b) (s c) j

theorem stage_third_routes (j : Under i) (a b c : P) :
    stagePair13 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s c) j)) =
    stagePair23 R i P s j a b c ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s b) (s c) j)) := by
  dsimp only [stagePair13,stagePair23]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedStageTriple_third_routes R i (s a) (s b) (s c) j

def fullProjection (j : Under i) (a b c : P) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i ((s a*s b)*s c) j))

def fullFirst (a b c : P) :=
  fullPair12 R i P s a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b)))

def stageFirst (j : Under i) (a b c : P) :=
  stagePair12 R i P s j a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s a) (s b) j))

def fullSecond (a b c : P) :=
  fullPair12 R i P s a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))

def stageSecond (j : Under i) (a b c : P) :=
  stagePair12 R i P s j a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s b) j))

def fullThird (a b c : P) :=
  fullPair13 R i P s a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s c)))

def stageThird (j : Under i) (a b c : P) :=
  stagePair13 R i P s j a b c ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s c) j))

variable {U : Scheme}
  (uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U)
  (uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U)

/-- The triple source is DEFINED by the 12 leg, not separately chosen. -/
def uTriple (a b c : P) : Spec (.of (fullTripleRing R i P s a b c)) ⟶ U :=
  fullPair12 R i P s a b c ≫ uPair a b

theorem uTriple_pair12 (a b c : P) :
    fullPair12 R i P s a b c ≫ uPair a b = uTriple R i P s uPair a b c := rfl

variable
  (hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b)
  (hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b)

include hleft in
 theorem uTriple_pair13 (a b c : P) :
    fullPair13 R i P s a b c ≫ uPair a c = uTriple R i P s uPair a b c := by
  dsimp only [uTriple]
  rw [← hleft a c, ← hleft a b, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ uP a) (full_first_routes R i P s a b c).symm

include hleft hright in
 theorem uTriple_pair23 (a b c : P) :
    fullPair23 R i P s a b c ≫ uPair b c = uTriple R i P s uPair a b c := by
  dsimp only [uTriple]
  rw [← hleft b c, ← hright a b, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ uP b) (full_second_routes R i P s a b c).symm

end VasiuICM.ActualTripleSource
#print axioms VasiuICM.ActualTripleSource.pair12_full_square
#print axioms VasiuICM.ActualTripleSource.pair13_full_square
#print axioms VasiuICM.ActualTripleSource.pair23_full_square
#print axioms VasiuICM.ActualTripleSource.uTriple_pair13
#print axioms VasiuICM.ActualTripleSource.uTriple_pair23
