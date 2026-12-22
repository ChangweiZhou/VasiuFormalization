import RequestProject.Crystalline.GroupSchemeOver

/-!
# Multiplication by `n` on a commutative group scheme

For an actual commutative group scheme `G/S` (see
`RequestProject/Crystalline/GroupSchemeOver.lean`) this file constructs the
**actual scheme morphism**

```text
[n] : G ⟶ G
```

using the group law, and proves the laws

```text
[0] = e ∘ π,   [1] = id,   [m + n] = m_G ∘ ([m], [n]),   [m * n] = [m] ∘ [n]
```

together with compatibility with base change.

This is load-bearing for the torsion schemes `G[n]` and, for `n = p^k`, for the
`p`-divisible torsion tower of an abelian scheme, i.e. for the objects consumed
by Va3, §5.2.2 (the `p`-divisible group of the abelian scheme `A`) and §5.4
(local deformation).

All the morphisms here are actual morphisms of schemes; `[n]` is defined as the
`n`-th power of the identity in the group `Hom_{Over S}(G, G)` attached to the
actual group object structure, i.e. it *is* the `n`-fold multiplication.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S)

/-- Multiplication by `n`, as an endomorphism of the group object `G` of the
category of `S`-schemes. -/
def mulByNOver (n : ℕ) : G.overObj ⟶ G.overObj := (𝟙 G.overObj) ^ n

/-- **Multiplication by `n`** on a commutative group scheme, an actual morphism
of schemes `G ⟶ G`. -/
def mulByN (n : ℕ) : G.carrier ⟶ G.carrier := (G.mulByNOver n).left

/-- `[n]` is a morphism over the base `S`. -/
@[simp] lemma mulByN_comp_hom (n : ℕ) : G.mulByN n ≫ G.hom = G.hom :=
  Over.w (G.mulByNOver n)

/-- `[0]` is the identity section composed with the structure morphism. -/
lemma mulByN_zero : G.mulByN 0 = G.hom ≫ G.one := by
  show ((1 : G.overObj ⟶ G.overObj)).left = _
  rfl

/-- `[1]` is the identity. -/
lemma mulByN_one : G.mulByN 1 = 𝟙 G.carrier := by
  show (((𝟙 G.overObj)) ^ 1).left = _
  rw [pow_one]
  rfl

/-- `[m + n]` is the product of `[m]` and `[n]`, i.e. the composition of
`([m], [n]) : G ⟶ G ×_S G` with the multiplication. -/
lemma mulByN_add (m n : ℕ) :
    G.mulByN (m + n) =
      pullback.lift (G.mulByN m) (G.mulByN n)
        (by rw [mulByN_comp_hom, mulByN_comp_hom]) ≫ G.mul := by
  show (((𝟙 G.overObj)) ^ (m + n)).left = _
  rw [pow_add]
  rfl

/-- `[m * n] = [m] ∘ [n]`. -/
lemma mulByN_mul (m n : ℕ) : G.mulByN (m * n) = G.mulByN m ≫ G.mulByN n := by
  show (((𝟙 G.overObj)) ^ (m * n)).left
      = ((((𝟙 G.overObj)) ^ m) ≫ (((𝟙 G.overObj)) ^ n)).left
  congr 1
  rw [pow_mul]
  have : ((𝟙 G.overObj) ^ m) ≫ ((𝟙 G.overObj) ^ n)
      = (((𝟙 G.overObj) ^ m) ≫ (𝟙 G.overObj)) ^ n := by
    have h := GrpObj.comp_zpow ((𝟙 G.overObj) ^ m) (𝟙 G.overObj) (n : ℤ)
    simpa using! h
  rw [this, Category.comp_id]

/-! ### Compatibility with base change -/

variable (g : T ⟶ S)

/-- The identity section of the base change is the base change of the identity
section. -/
@[reassoc]
lemma baseChange_one_comp_fst :
    (G.baseChange g).one ≫ pullback.fst G.hom g = g ≫ G.one := by
  show (η[(G.baseChange g).overObj]).left ≫ pullback.fst G.hom g = g ≫ G.one
  rw [Over.monObjMkPullbackSnd_one]
  simp

/-- The multiplication of the base change is the base change of the
multiplication. -/
@[reassoc]
lemma baseChange_mul_comp_fst :
    (G.baseChange g).mul ≫ pullback.fst G.hom g
      = pullback.lift (pullback.fst _ _ ≫ pullback.fst G.hom g)
          (pullback.snd _ _ ≫ pullback.fst G.hom g)
          (by
            have h1 : pullback.fst G.hom g ≫ G.hom = pullback.snd G.hom g ≫ g :=
              pullback.condition
            have h2 : pullback.fst (G.baseChange g).hom (G.baseChange g).hom
                  ≫ pullback.snd G.hom g
                = pullback.snd (G.baseChange g).hom (G.baseChange g).hom
                  ≫ pullback.snd G.hom g := pullback.condition
            rw [Category.assoc, Category.assoc, h1, ← Category.assoc, ← Category.assoc,
              h2]) ≫ G.mul := by
  show (μ[(G.baseChange g).overObj]).left ≫ pullback.fst G.hom g = _
  rw [Over.monObjMkPullbackSnd_mul, Over.comp_left, Category.assoc]
  have hmap : ((Over.pullback g).map (μ[G.overObj])).left ≫ pullback.fst G.hom g
      = pullback.fst (pullback.fst G.hom G.hom ≫ G.hom) g ≫ G.mul := by
    simp [Over.pullback]
  rw [hmap, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact Over.μ_pullback_left_fst_fst' G.hom G.hom
  · rw [Category.assoc, pullback.lift_snd]
    exact Over.μ_pullback_left_fst_snd' G.hom G.hom

/-- **Multiplication by `n` commutes with base change**: on the actual fibre
product `G ×_S T` the morphism `[n]` of the base change is compatible with `[n]`
of `G` along the projection. -/
theorem mulByN_baseChange (n : ℕ) :
    (G.baseChange g).mulByN n ≫ pullback.fst G.hom g
      = pullback.fst G.hom g ≫ G.mulByN n := by
  have hcond : pullback.fst G.hom g ≫ G.hom = pullback.snd G.hom g ≫ g :=
    pullback.condition
  induction n with
  | zero =>
    rw [mulByN_zero, mulByN_zero, Category.assoc, baseChange_one_comp_fst,
      ← Category.assoc, ← Category.assoc, hcond]
    exact (Category.assoc (pullback.snd G.hom g) g G.one).symm
  | succ k ih =>
    rw [mulByN_add, mulByN_add, Category.assoc, baseChange_mul_comp_fst,
      ← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact ih
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        mulByN_one, Category.id_comp, Category.comp_id]

end CommGroupSchemeOver

end VasiuICM
