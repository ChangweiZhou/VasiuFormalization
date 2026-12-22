import RequestProject.Crystalline.PDivisibleGroup

/-!
# Examples and non-vacuity for the abelian / `p`-divisible foundation

This module checks that all the carriers of `M-CRYS 1` actually elaborate and
that the constructions really are actual scheme constructions:

* the trivial commutative group scheme, its products and its base changes;
* multiplication by `n`, computed on the trivial group scheme;
* the actual torsion scheme `G[n]`, computed on the trivial group scheme
  (it is actually isomorphic to the base);
* the trivial (zero-dimensional) abelian scheme, i.e. a genuine inhabitant of
  `AbelianSchemeCore`, with actually verified smoothness, properness and
  geometric connectedness of the fibres;
* the finite-locally-free statement `AbelianSchemeTorsionFiniteFlatTheorem`,
  which is *proved* for the trivial abelian scheme, showing that the isolated
  theorem boundary of §7 is not vacuous;
* the actual `p`-divisible torsion tower of that abelian scheme.

Following the instructions for this round, no attempt is made to realise an
elliptic curve as an abelian scheme: that requires infrastructure which is not
available.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace Examples

variable (S : Scheme.{u}) (p : ℕ)

/-! ### The trivial commutative group scheme and its constructions -/

/-- The trivial commutative group scheme over `S` is an actual commutative group
scheme. -/
def trivialGroupScheme : CommGroupSchemeOver S := CommGroupSchemeOver.trivial S

/-- The product of the trivial group scheme with itself is an actual commutative
group scheme, whose carrier is an actual fibre product. -/
def trivialProduct : CommGroupSchemeOver S :=
  (CommGroupSchemeOver.trivial S).prod (CommGroupSchemeOver.trivial S)

example : (trivialProduct S).carrier = Limits.pullback (𝟙 S) (𝟙 S) := rfl

/-- Base change of the trivial group scheme along an actual morphism of schemes. -/
def trivialBaseChange {T : Scheme.{u}} (g : T ⟶ S) : CommGroupSchemeOver T :=
  (CommGroupSchemeOver.trivial S).baseChange g

example {T : Scheme.{u}} (g : T ⟶ S) :
    (trivialBaseChange S g).carrier = Limits.pullback (𝟙 S) g := rfl

/-! ### Multiplication by `n` and torsion -/

example (k : ℕ) : (CommGroupSchemeOver.trivial S).mulByN k = 𝟙 S :=
  CommGroupSchemeOver.trivial_mulByN S k

/-- The actual torsion scheme of the trivial group scheme is actually isomorphic
to the base. -/
example (k : ℕ) : S ≅ (CommGroupSchemeOver.trivial S).torsionCarrier k :=
  PDivisibleGroup.trivialTorsionIso S k

/-- The structure morphism of `(trivial S)[k]` is an actual isomorphism. -/
instance isIso_trivial_torsionStruct (k : ℕ) :
    IsIso ((CommGroupSchemeOver.trivial S).torsionStruct k) := by
  have hcond : (CommGroupSchemeOver.trivial S).torsionIncl k
      = (CommGroupSchemeOver.trivial S).torsionStruct k := by
    have h := (CommGroupSchemeOver.trivial S).torsionIncl_comp_mulByN k
    simpa [CommGroupSchemeOver.trivial_mulByN] using! h
  rw [← hcond]
  exact (inferInstance : IsIso (PDivisibleGroup.trivialTorsionIso S k).inv)

/-- The torsion schemes of the trivial group scheme are actually finite locally
free over the base. -/
theorem isFiniteLocallyFree_trivial_torsion (k : ℕ) :
    IsFiniteLocallyFreeMorphism ((CommGroupSchemeOver.trivial S).torsion k).hom := by
  show IsFinite ((CommGroupSchemeOver.trivial S).torsionStruct k)
    ∧ Flat ((CommGroupSchemeOver.trivial S).torsionStruct k)
    ∧ LocallyOfFinitePresentation ((CommGroupSchemeOver.trivial S).torsionStruct k)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### The trivial abelian scheme -/

/-- **The trivial (zero-dimensional) abelian scheme over `S`.**

All three geometric conditions are actually verified: the identity morphism is
smooth and proper, and its geometric fibres are the spectra of the given
algebraically closed fields, which are connected. -/
def trivialAbelianScheme : AbelianSchemeCore S where
  toCommGroupSchemeOver := CommGroupSchemeOver.trivial S
  smooth_hom := by
    show Smooth (𝟙 S)
    infer_instance
  isProper_hom := by
    show IsProper (𝟙 S)
    infer_instance
  connected_fibres := by
    intro K _ _ s
    haveI : IsIso (CommGroupSchemeOver.trivial S).hom := by
      show IsIso (𝟙 S)
      infer_instance
    haveI : IsIso (pullback.snd (CommGroupSchemeOver.trivial S).hom s) := inferInstance
    let e := Scheme.homeoOfIso
      (asIso (pullback.snd (CommGroupSchemeOver.trivial S).hom s))
    exact e.symm.surjective.connectedSpace e.symm.continuous

@[simp] lemma trivialAbelianScheme_carrier : (trivialAbelianScheme S).carrier = S := rfl

@[simp] lemma trivialAbelianScheme_hom : (trivialAbelianScheme S).hom = 𝟙 S := rfl

/-- **The finite-locally-free statement of §7 is non-vacuous**: it actually holds
for the trivial abelian scheme, for every prime `p`. -/
theorem trivialAbelianScheme_torsionFiniteFlat :
    AbelianSchemeTorsionFiniteFlatTheorem (trivialAbelianScheme S) p :=
  fun _ n => isFiniteLocallyFree_trivial_torsion S (p ^ n)

/-- The actual `p`-divisible torsion tower of the trivial abelian scheme; its
stages are the actual torsion schemes `A[p^n]`. -/
def trivialTorsionTower : TorsionTowerData S :=
  (trivialAbelianScheme S).pDivisibleTorsionTower p

example (n : ℕ) :
    (trivialTorsionTower S p).stage n = (trivialAbelianScheme S).torsion (p ^ n) := rfl

/-- The trivial `p`-divisible group is an actual inhabitant of the abstract
carrier of §9. -/
def trivialPDivisibleGroup : PDivisibleGroup S p := PDivisibleGroup.trivial S p

end Examples

end VasiuICM
