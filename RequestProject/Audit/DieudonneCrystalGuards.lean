import RequestProject.Crystalline.DieudonneCrystalBoundaries
import RequestProject.Crystalline.FModuleTensor

/-!
# Build-failing guards for the M-CRYS 4 candidate crystalline layer

These guards are about the `Hom`-into-Witt **candidate** (round M-CRYS 4A
quarantine); the source-fidelity guards for Vasiu's/Messing's object are in
`RequestProject/Audit/DieudonneSourceFidelityGuards.lean`.

This module contains no new mathematics.  It fails the build if any
load-bearing declaration of the round disappears or changes shape, in
particular if

* the candidate module of a `p`-divisible group stops being built from the
  **actual** `Hom`-groups of the actual group schemes (the guard forces
  `stageModule` to be definitionally the `Hom`-module of the actual stage);
* the relations `F V = V F = p` stop being theorems about that object;
* the Hodge filtration stops being an actual `Submodule`;
* the crystal / universal-vector-extension / de Rham statements stop being
  typed statements about the actual objects.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Audit

open VasiuICM

section

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}
variable (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)

/-- Guard: the level-`n` candidate module really is the `Hom`-group of the
actual group scheme `G.stage n` into the actual coefficient object. -/
example (n : ℕ) :
    stageModule G Co n = HomModule (Co.act n) (G.stage n).overObj := rfl

/-- Guard: the candidate module's carrier really is the inverse limit
submodule. -/
example : (homWittCandidateModule G Co).carrier = compatibleFamilies G Co := rfl

/-- Guard: `F V = p` is a theorem about the constructed object. -/
example (x : (homWittCandidateModule G Co).carrier) :
    (homWittCandidateModule G Co).F ((homWittCandidateModule G Co).V x) = (p : Λ) • x :=
  (homWittCandidateModule G Co).F_V x

/-- Guard: `V F = p` is a theorem about the constructed object. -/
example (x : (homWittCandidateModule G Co).carrier) :
    (homWittCandidateModule G Co).V ((homWittCandidateModule G Co).F x) = (p : Λ) • x :=
  (homWittCandidateModule G Co).V_F x

/-- Guard: `F` is `σ`-semilinear. -/
example (a : Λ) (x : (homWittCandidateModule G Co).carrier) :
    (homWittCandidateModule G Co).F (a • x) = sigma a • (homWittCandidateModule G Co).F x :=
  (homWittCandidateModule G Co).F_semilinear a x

/-- Guard: the image of the Verschiebung is an actual `Λ`-submodule. -/
example : Submodule Λ (homWittCandidateModule G Co).carrier :=
  (homWittCandidateModule G Co).verImage

/-- Guard: the quotient by the image of the Verschiebung is killed by `p`. -/
example (x : (homWittCandidateModule G Co).carrier ⧸ (homWittCandidateModule G Co).verImage) :
    (p : Λ) • x = 0 :=
  (homWittCandidateModule G Co).verQuotient_p_smul_eq_zero x

/-- Guard: duality of `F`-`V` modules exchanges `F` and `V`. -/
example : FVModule.{u, u} Λ sigma p := (homWittCandidateModule G Co).dual

/-- Guard: tensor products of the underlying `F`-modules exist. -/
example : FModule.{u, u} Λ (sigma : Λ →+* Λ) :=
  FModule.tensor (homWittCandidateModule G Co).toFModule (homWittCandidateModule G Co).toFModule

/-- Guard: contravariant functoriality is available. -/
example (H : PDivisibleGroup S p) (u : PDivisibleGroup.Hom G H) :
    FVModule.Hom (homWittCandidateModule H Co) (homWittCandidateModule G Co) :=
  homWittCandidateMap Co u

end

section

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- Guard: the perfect-field candidate module is the general construction at
`S = Spec k`, `Λ = W(k)`, `σ` = Witt Frobenius. -/
example (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p) :
    perfectFieldHomWittCandidateModule p k Co G = homWittCandidateModule G Co := rfl

/-- Guard: the two candidate-side boundaries are propositions about the actual
objects, and are not proved anywhere. -/
example (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p) : Prop :=
  HomWittCandidateFiniteFreeStatement p k Co

example (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p) : Prop :=
  HomWittCandidateFullyFaithfulStatement p k Co

/-- Guard: the crystal extension boundary is stated with the actual crystal
carrier of M-CRYS 3 and the actual Witt PD thickenings. -/
example (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p) : Prop :=
  HomWittCandidateCrystalExtensionStatement p k Co G

/-- Guard: the de Rham comparison is a typed isomorphism statement, not an
opaque predicate. -/
example (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (A : AbelianSchemeCore (specOfField k)) (hA : A.IsogenyTheorem p)
    (dR : DeRhamRealization (𝕎 k)) : Prop :=
  HomWittCandidateDeRhamComparisonStatement p k Co A hA dR

end

/-- Guard: uniqueness of the universal vector extension is a theorem here. -/
example {S : Scheme.{u}} {Vec : CommGroupSchemeOver S → Prop}
    {A : CommGroupSchemeOver S} {X Y : VectorExtension Vec A}
    (hX : IsUniversalVectorExtension X) (hY : IsUniversalVectorExtension Y) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, ∃ g : Y.E.overObj ⟶ X.E.overObj,
      IsMonHom f ∧ IsMonHom g ∧ f ≫ Y.proj = X.proj ∧ g ≫ X.proj = Y.proj ∧
        f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ :=
  isUniversalVectorExtension_unique_iso hX hY

end Audit
end Dieudonne
end Va3
