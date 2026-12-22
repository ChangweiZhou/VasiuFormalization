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

compatible with the actual torsion inclusions.

**Caveat: the carrier alone is *not* a Barsotti–Tate group.**  The fields of
`PDivisibleGroup` encode "`G_n` is finite locally free, killed by `p^n`, and is
the `p^n`-torsion of `G_{n+1}`", but they do **not** encode `p`-divisibility,
i.e. that `[p] : G_{n+1} ⟶ G_n` is an epimorphism of fppf sheaves
(equivalently, that `G_n` has constant-height rank `p^{nh}`).  For instance the
tower `G_0 = 0`, `G_n = μ_p` (`n ≥ 1`) with identity transitions satisfies every
field (see `RequestProject/Crystalline/BarsottiTateCounterexample.lean`).  The
missing condition is supplied separately by the predicate
`VasiuICM.PDivisibleGroup.IsBarsottiTate` below: the actual morphism
`[p] : G_{n+1} ⟶ G_n` (`VasiuICM.PDivisibleGroup.pMul`) is flat and surjective.

## Main declarations

* `VasiuICM.PDivisibleGroup` — the abstract carrier (without divisibility).
* `VasiuICM.PDivisibleGroup.toTorsionTowerData` — the underlying actual tower.
* `VasiuICM.PDivisibleGroup.pMul` — the actual morphism `[p] : G_{n+1} ⟶ G_n`.
* `VasiuICM.PDivisibleGroup.IsBarsottiTate` — the `p`-divisibility condition.
* `VasiuICM.PDivisibleGroup.trivial` — the trivial `p`-divisible group,
  showing that the carrier is non-vacuous; it is Barsotti–Tate
  (`VasiuICM.PDivisibleGroup.trivial_isBarsottiTate`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

/-- **Abstract `p`-power torsion tower carrier over a base scheme.**

*Warning*: despite its name this structure does **not** include
`p`-divisibility; a Barsotti–Tate group is a `PDivisibleGroup` satisfying
`VasiuICM.PDivisibleGroup.IsBarsottiTate`.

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

/-! ### The `p`-divisibility (Barsotti–Tate) condition -/

section BarsottiTate

variable (G : PDivisibleGroup S p)

/-- Multiplication by `p` on `G_{n+1}` lands in the `p^n`-torsion
`G_{n+1}[p^n]`, because `[p^n] ∘ [p] = [p^{n+1}]` kills `G_{n+1}`. -/
def pMulToTorsion (n : ℕ) :
    (G.stage (n + 1)).carrier ⟶ (G.stage (n + 1)).torsionCarrier (p ^ n) :=
  pullback.lift ((G.stage (n + 1)).mulByN p) (G.stage (n + 1)).hom (by
    rw [← CommGroupSchemeOver.mulByN_mul, ← pow_succ', G.killed_by (n + 1)])

/-- **The actual morphism `[p] : G_{n+1} ⟶ G_n`**: multiplication by `p` on
`G_{n+1}`, corestricted to `G_{n+1}[p^n]` and transported to `G_n` along the
exactness isomorphism `G_n ≅ G_{n+1}[p^n]`.  It is characterised by
`pMul_comp_transition` and `pMul_unique`. -/
def pMul (n : ℕ) : (G.stage (n + 1)).carrier ⟶ (G.stage n).carrier :=
  G.pMulToTorsion n ≫ (G.torsionIso n).inv

/-- `[p] : G_{n+1} ⟶ G_n` followed by the inclusion `G_n ⟶ G_{n+1}` is
multiplication by `p` on `G_{n+1}`. -/
@[reassoc]
lemma pMul_comp_transition (n : ℕ) :
    G.pMul n ≫ G.transition n = (G.stage (n + 1)).mulByN p := by
  rw [pMul, ← G.torsionIso_comp_incl n, Category.assoc, Iso.inv_hom_id_assoc]
  exact pullback.lift_fst _ _ _

/-- `pMul` is the *unique* morphism lifting `[p]` through the closed immersion
`G_n ⟶ G_{n+1}`. -/
lemma pMul_unique (n : ℕ) (f : (G.stage (n + 1)).carrier ⟶ (G.stage n).carrier)
    (hf : f ≫ G.transition n = (G.stage (n + 1)).mulByN p) : f = G.pMul n := by
  haveI := G.transition_isClosedImmersion n
  rw [← cancel_mono (G.transition n), hf, pMul_comp_transition]

/-- `[p] : G_{n+1} ⟶ G_n` is a morphism over the base. -/
@[reassoc]
lemma pMul_comp_hom (n : ℕ) : G.pMul n ≫ (G.stage n).hom = (G.stage (n + 1)).hom := by
  rw [← G.transition_hom n, pMul_comp_transition_assoc,
    CommGroupSchemeOver.mulByN_comp_hom]

/-- **The Barsotti–Tate (`p`-divisibility) condition** on a `PDivisibleGroup`:
for every `n`, the actual morphism `[p] : G_{n+1} ⟶ G_n` (`pMul`) is flat and
surjective.

*Faithfulness.*  For a tower with `G_n = G_{n+1}[p^n]` (which the carrier
provides), the classical definition of a Barsotti–Tate group (Messing,
*The crystals associated to Barsotti–Tate groups*, I.1; Grothendieck) asks that
`[p] : G ⟶ G` be an epimorphism of fppf sheaves on `G = lim→ G_n`, which is
equivalent to asking that every `[p] : G_{n+1} ⟶ G_n` be an fppf epimorphism.
Since `G_{n+1}`, `G_n` are finite locally free over `S`, the morphism
`[p] : G_{n+1} ⟶ G_n` is automatically finite and locally of finite
presentation, so it is an fppf epimorphism as soon as it is flat and
surjective (it is then an fppf covering).  Conversely an fppf epimorphism of
finite locally free group schemes is faithfully flat (Grothendieck's
fibre-wise flatness criterion; not formalised here).  We therefore state the
condition in the Mathlib-expressible form "flat ∧ surjective".  The equivalent
height formulation (`rk G_n = p^{nh}` for a locally constant `h`) is not used,
since the pinned Mathlib has no rank API for finite locally free morphisms. -/
structure IsBarsottiTate : Prop where
  /-- `[p] : G_{n+1} ⟶ G_n` is flat. -/
  flat_pMul : ∀ n, Flat (G.pMul n)
  /-- `[p] : G_{n+1} ⟶ G_n` is surjective. -/
  surjective_pMul : ∀ n, Surjective (G.pMul n)

end BarsottiTate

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
      simpa [CommGroupSchemeOver.trivial_mulByN] using! h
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

/-- On the trivial `p`-divisible group, `[p] : G_{n+1} ⟶ G_n` is the identity. -/
lemma trivial_pMul (n : ℕ) : (trivial S p).pMul n = (𝟙 S : S ⟶ S) := by
  refine (pMul_unique (trivial S p) n (𝟙 S : S ⟶ S) ?_).symm
  show 𝟙 S ≫ 𝟙 S = (CommGroupSchemeOver.trivial S).mulByN p
  rw [CommGroupSchemeOver.trivial_mulByN, Category.id_comp]

/-- **The trivial `p`-divisible group is Barsotti–Tate.** -/
theorem trivial_isBarsottiTate : (trivial S p).IsBarsottiTate where
  flat_pMul n := by
    rw [trivial_pMul]
    exact (inferInstance : Flat (𝟙 S))
  surjective_pMul n := by
    rw [trivial_pMul]
    exact (inferInstance : Surjective (𝟙 S))

end Trivial

end PDivisibleGroup

end VasiuICM
