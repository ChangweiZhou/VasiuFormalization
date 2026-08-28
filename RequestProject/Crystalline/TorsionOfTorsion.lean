import RequestProject.Crystalline.TorsionHom
import RequestProject.Crystalline.PDivisibleTower

/-!
# The Barsotti–Tate torsion identity `G[m] ≅ G[m'][m]`

For a commutative group scheme `G/S` and `m ∣ m'` the actual scheme `G[m]` is
the `m`-torsion of the actual scheme `G[m']`.  In the Barsotti–Tate situation
`m = p^n`, `m' = p^(n+1)` this is the exactness input

```text
A[p^n]  ≅  (A[p^(n+1)])[p^n]
```

of Va3, §5.2.2, i.e. the `torsionIso` field of `VasiuICM.PDivisibleGroup`.  It
is here an **actual isomorphism of the actually constructed torsion schemes**,
proved from the universal property of the actual fibre products; no abstract
exactness predicate and no fppf sheaf theory is used.

The morphism is moreover compatible with the actual transition morphism
`G[m] ⟶ G[m']` of `RequestProject/Crystalline/PDivisibleTower.lean`
(`torsionTorsionIso_hom_comp_incl`), which is exactly the compatibility required
by `VasiuICM.PDivisibleGroup.torsionIso_comp_incl`.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.torsionTorsionHom` — the actual morphism
  `G[m] ⟶ G[m'][m]`.
* `VasiuICM.CommGroupSchemeOver.torsionTorsionIso` — it is an isomorphism.
* `VasiuICM.CommGroupSchemeOver.torsionTorsionIso_hom_comp_incl` — compatibility
  with the transition morphism of the torsion tower.
* `VasiuICM.AbelianSchemeCore.pTorsionIso` — the `p`-power case for an abelian
  scheme.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S : Scheme.{u}} (G : CommGroupSchemeOver S) {m m' : ℕ} (h : m ∣ m')

/-- **The actual morphism `G[m] ⟶ (G[m'])[m]`** for `m ∣ m'`: on the actual
fibre products it is induced by the transition `G[m] ⟶ G[m']` together with the
structure morphism to the base. -/
def torsionTorsionHom :
    G.torsionCarrier m ⟶ (G.torsion m').torsionCarrier m :=
  pullback.lift (G.torsionMap h) (G.torsionStruct m) (by
    rw [← cancel_mono (G.torsionIncl m'), Category.assoc, Category.assoc,
      torsion_mulByN_comp_torsionIncl, torsion_one_comp_torsionIncl,
      ← Category.assoc, G.torsionMap_comp_incl h]
    exact G.torsionIncl_comp_mulByN m)

/-- **The actual morphism `(G[m'])[m] ⟶ G[m]`** for `m ∣ m'`: it is induced by
the composite inclusion `(G[m'])[m] ⟶ G[m'] ⟶ G`. -/
def torsionTorsionInv (m m' : ℕ) :
    (G.torsion m').torsionCarrier m ⟶ G.torsionCarrier m :=
  pullback.lift ((G.torsion m').torsionIncl m ≫ G.torsionIncl m')
    ((G.torsion m').torsionStruct m) (by
      rw [Category.assoc, ← torsion_mulByN_comp_torsionIncl, ← Category.assoc,
        (G.torsion m').torsionIncl_comp_mulByN m, Category.assoc,
        torsion_one_comp_torsionIncl])

@[simp] lemma torsionTorsionHom_comp_incl :
    G.torsionTorsionHom h ≫ (G.torsion m').torsionIncl m = G.torsionMap h :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionTorsionHom_comp_struct :
    G.torsionTorsionHom h ≫ (G.torsion m').torsionStruct m = G.torsionStruct m :=
  pullback.lift_snd _ _ _

@[simp] lemma torsionTorsionInv_comp_incl :
    G.torsionTorsionInv m m' ≫ G.torsionIncl m
      = (G.torsion m').torsionIncl m ≫ G.torsionIncl m' :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionTorsionInv_comp_struct :
    G.torsionTorsionInv m m' ≫ G.torsionStruct m = (G.torsion m').torsionStruct m :=
  pullback.lift_snd _ _ _

/-- **The Barsotti–Tate torsion identity**: for `m ∣ m'` the actual scheme
`G[m]` *is* the actual `m`-torsion of the actual scheme `G[m']`, by an actual
isomorphism of schemes. -/
def torsionTorsionIso :
    G.torsionCarrier m ≅ (G.torsion m').torsionCarrier m where
  hom := G.torsionTorsionHom h
  inv := G.torsionTorsionInv m m'
  hom_inv_id := by
    apply pullback.hom_ext
    · show (G.torsionTorsionHom h ≫ G.torsionTorsionInv m m') ≫ G.torsionIncl m
        = 𝟙 _ ≫ G.torsionIncl m
      rw [Category.assoc, torsionTorsionInv_comp_incl, ← Category.assoc,
        torsionTorsionHom_comp_incl, G.torsionMap_comp_incl h, Category.id_comp]
    · show (G.torsionTorsionHom h ≫ G.torsionTorsionInv m m') ≫ G.torsionStruct m
        = 𝟙 _ ≫ G.torsionStruct m
      rw [Category.assoc, torsionTorsionInv_comp_struct,
        torsionTorsionHom_comp_struct, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · show (G.torsionTorsionInv m m' ≫ G.torsionTorsionHom h)
          ≫ (G.torsion m').torsionIncl m
        = 𝟙 _ ≫ (G.torsion m').torsionIncl m
      rw [Category.assoc, torsionTorsionHom_comp_incl, Category.id_comp,
        ← cancel_mono (G.torsionIncl m'), Category.assoc, G.torsionMap_comp_incl h,
        torsionTorsionInv_comp_incl]
    · show (G.torsionTorsionInv m m' ≫ G.torsionTorsionHom h)
          ≫ (G.torsion m').torsionStruct m
        = 𝟙 _ ≫ (G.torsion m').torsionStruct m
      rw [Category.assoc, torsionTorsionHom_comp_struct,
        torsionTorsionInv_comp_struct, Category.id_comp]

@[simp] lemma torsionTorsionIso_hom :
    (G.torsionTorsionIso h).hom = G.torsionTorsionHom h := rfl

/-- **Compatibility of the torsion identity with the transition morphism of the
torsion tower**: composing `G[m] ≅ G[m'][m]` with the inclusion
`G[m'][m] ⟶ G[m']` gives back the actual transition `G[m] ⟶ G[m']`.

This is exactly the field `torsionIso_comp_incl` of
`VasiuICM.PDivisibleGroup`. -/
lemma torsionTorsionIso_hom_comp_incl :
    (G.torsionTorsionIso h).hom ≫ (G.torsion m').torsionIncl m = G.torsionMap h :=
  G.torsionTorsionHom_comp_incl h

end CommGroupSchemeOver

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S) (p n : ℕ)

/-- **The Barsotti–Tate exactness isomorphism for an abelian scheme**:

```text
A[p^n] ≅ (A[p^(n+1)])[p^n],
```

an actual isomorphism of the actually constructed torsion schemes of Va3,
§5.2.2. -/
def pTorsionIso :
    (A.torsionStage p n).carrier
      ≅ (A.torsionStage p (n + 1)).torsionCarrier (p ^ n) :=
  A.toCommGroupSchemeOver.torsionTorsionIso (pow_dvd_pow p n.le_succ)

/-- The Barsotti–Tate isomorphism of an abelian scheme is compatible with the
actual transition morphism `A[p^n] ⟶ A[p^(n+1)]` of the torsion tower. -/
lemma pTorsionIso_hom_comp_incl :
    (A.pTorsionIso p n).hom
        ≫ (A.torsionStage p (n + 1)).torsionIncl (p ^ n)
      = A.torsionTransition p n :=
  A.toCommGroupSchemeOver.torsionTorsionIso_hom_comp_incl _

end AbelianSchemeCore

end VasiuICM
