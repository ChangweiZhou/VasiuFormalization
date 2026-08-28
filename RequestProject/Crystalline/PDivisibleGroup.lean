import RequestProject.Crystalline.PDivisibleTower

/-!
# An abstract `p`-divisible group carrier

After the actual torsion tower of an abelian scheme
(`RequestProject/Crystalline/PDivisibleTower.lean`) this module formulates the
abstract carrier

```text
PDivisibleGroup S p
```

of a Barsotti–Tate group over a base scheme `S`, in the shape in which Va3,
§5.2.2 uses "the `p`-divisible group of the abelian scheme `A`".

Every stage is an **actual finite locally free commutative group scheme** over
`S` (no stage is an arbitrary `Type`), the transitions are **actual closed
immersions of schemes**, and the exactness condition is expressed by **actual
isomorphisms of actual schemes**

```text
G_n ≅ G_{n+1}[p^n]
```

compatible with the actual torsion inclusions.  This is the honest replacement
for the fppf-quotient formulation, whose sheaf-theoretic input
(`G_{n+1}/G_n ≅ G_{n+1}` etc.) is not available in the current Mathlib.

## Main declarations

* `VasiuICM.PDivisibleGroup` — the abstract carrier.
* `VasiuICM.PDivisibleGroup.toTorsionTowerData` — the underlying actual tower.
* `VasiuICM.PDivisibleGroup.trivial` — the trivial `p`-divisible group,
  showing that the carrier is non-vacuous.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

/-- **Abstract `p`-divisible (Barsotti–Tate) group over a base scheme.**

The data are actual commutative group schemes `G_n` over `S`, finite locally
free over the base, actual closed immersions `G_n ⟶ G_{n+1}`, the actual
equality `[p^n] = e ∘ π` on `G_n` (i.e. `p^n` kills `G_n`), and actual
isomorphisms of schemes `G_n ≅ G_{n+1}[p^n]` onto the actually constructed
torsion schemes, compatible with the transitions. -/
structure PDivisibleGroup (S : Scheme.{u}) (p : ℕ) where
  /-- The stages `G_n` of the `p`-divisible group. -/
  stage : ℕ → CommGroupSchemeOver S
  /-- Each stage is finite locally free over the base. -/
  finiteLocallyFree : ∀ n, IsFiniteLocallyFreeMorphism (stage n).hom
  /-- The transition morphisms `G_n ⟶ G_{n+1}`. -/
  transition : ∀ n, (stage n).carrier ⟶ (stage (n + 1)).carrier
  /-- The transitions are morphisms over the base. -/
  transition_hom : ∀ n, transition n ≫ (stage (n + 1)).hom = (stage n).hom
  /-- The transitions are closed immersions. -/
  transition_isClosedImmersion : ∀ n, IsClosedImmersion (transition n)
  /-- `p^n` kills `G_n`. -/
  killed_by : ∀ n, (stage n).mulByN (p ^ n) = (stage n).hom ≫ (stage n).one
  /-- Exactness: `G_n` is the `p^n`-torsion of `G_{n+1}`, as an actual
  isomorphism of actual schemes. -/
  torsionIso : ∀ n, (stage n).carrier ≅ (stage (n + 1)).torsionCarrier (p ^ n)
  /-- The exactness isomorphism is compatible with the transition morphism. -/
  torsionIso_comp_incl : ∀ n,
    (torsionIso n).hom ≫ (stage (n + 1)).torsionIncl (p ^ n) = transition n

namespace PDivisibleGroup

variable {S : Scheme.{u}} {p : ℕ}

/-- The actual tower of commutative group schemes underlying a `p`-divisible
group. -/
def toTorsionTowerData (G : PDivisibleGroup S p) : TorsionTowerData S where
  stage := G.stage
  transition := G.transition
  transition_hom := G.transition_hom
  transition_isClosedImmersion := G.transition_isClosedImmersion

/-! ### Non-vacuity: the trivial `p`-divisible group -/

section Trivial

variable (S) (p)

/-- Multiplication by `k` on the trivial group scheme is the identity. -/
lemma _root_.VasiuICM.CommGroupSchemeOver.trivial_mulByN (k : ℕ) :
    (CommGroupSchemeOver.trivial S).mulByN k = 𝟙 S := by
  show ((𝟙 (CommGroupSchemeOver.trivial S).overObj) ^ k).left = 𝟙 S
  rw [toUnit_unique ((𝟙 (CommGroupSchemeOver.trivial S).overObj) ^ k)
    (𝟙 (CommGroupSchemeOver.trivial S).overObj)]
  rfl

/-- The identity section of the trivial group scheme is the identity. -/
@[simp] lemma _root_.VasiuICM.CommGroupSchemeOver.trivial_one :
    (CommGroupSchemeOver.trivial S).one = 𝟙 S := rfl

/-- The comparison morphism `S ⟶ (trivial S)[k]` of the trivial group scheme. -/
def trivialTorsionHom (k : ℕ) : S ⟶ (CommGroupSchemeOver.trivial S).torsionCarrier k :=
  pullback.lift (𝟙 S) (𝟙 S) (by
    rw [CommGroupSchemeOver.trivial_mulByN, CommGroupSchemeOver.trivial_one])

/-- **The torsion schemes of the trivial group scheme are trivial**: the actual
scheme `(trivial S)[k]` is actually isomorphic to `S`. -/
def trivialTorsionIso (k : ℕ) : S ≅ (CommGroupSchemeOver.trivial S).torsionCarrier k where
  hom := trivialTorsionHom S k
  inv := (CommGroupSchemeOver.trivial S).torsionIncl k
  hom_inv_id := pullback.lift_fst _ _ _
  inv_hom_id := by
    have hcond : (CommGroupSchemeOver.trivial S).torsionIncl k
        = (CommGroupSchemeOver.trivial S).torsionStruct k := by
      have h := (CommGroupSchemeOver.trivial S).torsionIncl_comp_mulByN k
      simpa [CommGroupSchemeOver.trivial_mulByN] using h
    apply pullback.hom_ext
    · rw [Category.assoc]
      show _ ≫ pullback.lift (𝟙 S) (𝟙 S) _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
      rfl
    · rw [Category.assoc]
      show _ ≫ pullback.lift (𝟙 S) (𝟙 S) _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.comp_id, Category.id_comp]
      exact hcond

/-- The structure morphism of the torsion scheme of the trivial group scheme is
the second projection, and it is an isomorphism. -/
lemma trivialTorsionIso_hom_comp_struct (k : ℕ) :
    (trivialTorsionIso S k).hom ≫ (CommGroupSchemeOver.trivial S).torsionStruct k = 𝟙 S :=
  pullback.lift_snd _ _ _

/-- **The trivial `p`-divisible group over `S`**: every stage is the trivial
commutative group scheme.  This shows the carrier `PDivisibleGroup` is
non-vacuous, with all of its fields actually verified. -/
def trivial : PDivisibleGroup S p where
  stage _ := CommGroupSchemeOver.trivial S
  finiteLocallyFree _ := by
    show IsFinite (𝟙 S) ∧ Flat (𝟙 S) ∧ LocallyOfFinitePresentation (𝟙 S)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  transition _ := 𝟙 S
  transition_hom _ := Category.id_comp _
  transition_isClosedImmersion _ := by
    show IsClosedImmersion (𝟙 S)
    infer_instance
  killed_by n := by
    rw [CommGroupSchemeOver.trivial_mulByN]
    exact (Category.id_comp (𝟙 S)).symm
  torsionIso n := trivialTorsionIso S (p ^ n)
  torsionIso_comp_incl n := (trivialTorsionIso S (p ^ n)).hom_inv_id

end Trivial

end PDivisibleGroup

end VasiuICM
