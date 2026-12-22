import RequestProject.Crystalline.TorsionScheme

/-!
# The torsion inclusion is a homomorphism of group schemes

This module upgrades the actual inclusion

```text
G[n] ⟶ G
```

of `RequestProject/Crystalline/TorsionScheme.lean` from a bare morphism of
schemes to an **actual homomorphism of group schemes over `S`**, and derives the
two consequences that the Barsotti–Tate constructions of Va3, §5.2.2 need:

* multiplication by `k` on `G[n]` is the restriction of multiplication by `k` on
  `G` (`torsion_mulByN_comp_torsionIncl`);
* `n` actually kills `G[n]` *as a group scheme*, i.e. `[n] = e ∘ π` holds as an
  actual equality of morphisms `G[n] ⟶ G[n]` (`torsion_mulByN_self`), which is
  the `killed_by` field of `VasiuICM.PDivisibleGroup`.

Both are proved, not assumed; the only inputs are the kernel machinery of
`RequestProject/Crystalline/KernelGroupObject.lean` and the fact that the
identity section is a split monomorphism.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.torsionInclOver` — the inclusion as a morphism
  of the category of `S`-schemes.
* `VasiuICM.CommGroupSchemeOver.isMonHom_torsionInclOver` — it is a homomorphism
  of group objects.
* `VasiuICM.CommGroupSchemeOver.torsion_mulByN_comp_torsionIncl`
* `VasiuICM.CommGroupSchemeOver.torsion_one_comp_torsionIncl`
* `VasiuICM.CommGroupSchemeOver.mono_torsionIncl`
* `VasiuICM.CommGroupSchemeOver.torsion_mulByN_self`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S : Scheme.{u}} (G : CommGroupSchemeOver S) (n : ℕ)

/-- The actual inclusion `G[n] ⟶ G`, as a morphism of the category of
`S`-schemes. -/
def torsionInclOver : (G.torsion n).overObj ⟶ G.overObj :=
  Over.homMk (G.torsionIncl n) (G.torsionIncl_comp_hom n)

@[simp] lemma torsionInclOver_left :
    (G.torsionInclOver n).left = G.torsionIncl n := rfl

/-- **The inclusion `G[n] ⟶ G` is an actual homomorphism of group schemes.**

This is the Yoneda criterion of
`VasiuICM.isMonHom_of_kernel_representableBy` applied to the actual
representation of `G[n]` as the kernel of `[n]`. -/
instance isMonHom_torsionInclOver : IsMonHom (G.torsionInclOver n) := by
  have h : letI := G.torsionGrpObj n
      IsMonHom (show G.torsionOver n ⟶ G.overObj from G.torsionInclOver n) :=
    isMonHom_of_kernel_representableBy _ (G.mulByNOver n) (G.torsionRepresentableBy n) _
      (fun a => by apply Over.OverMorphism.ext; rfl)
  exact h

/-- **Multiplication by `k` on `G[n]` is the restriction of multiplication by
`k` on `G`.** -/
lemma torsion_mulByN_comp_torsionIncl (k : ℕ) :
    (G.torsion n).mulByN k ≫ G.torsionIncl n = G.torsionIncl n ≫ G.mulByN k := by
  have h : ((𝟙 (G.torsion n).overObj) ^ k) ≫ G.torsionInclOver n
      = G.torsionInclOver n ≫ ((𝟙 G.overObj) ^ k) := by
    rw [MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]
  simpa [mulByN, mulByNOver] using! congrArg CommaMorphism.left h

/-- **The identity section of `G[n]` is the identity section of `G`.** -/
lemma torsion_one_comp_torsionIncl :
    (G.torsion n).one ≫ G.torsionIncl n = G.one := by
  have h : η[(G.torsion n).overObj] ≫ G.torsionInclOver n = η[G.overObj] :=
    IsMonHom.one_hom _
  have h2 := congrArg CommaMorphism.left h
  rw [Over.comp_left] at h2
  exact h2

/-- The identity section of a group scheme is a split monomorphism, since it is
an actual section of the structure morphism. -/
instance isSplitMono_one : IsSplitMono G.one := ⟨⟨⟨G.hom, G.one_hom⟩⟩⟩

/-- **The inclusion `G[n] ⟶ G` is a monomorphism**, being the base change of the
identity section (a split monomorphism) along `[n]`.  No separatedness
hypothesis is needed for this. -/
instance mono_torsionIncl : Mono (G.torsionIncl n) := by
  show Mono (pullback.fst (G.mulByN n) G.one)
  infer_instance

/-- **`n` kills `G[n]` as a group scheme**: the actual equality of scheme
morphisms `[n] = e ∘ π` on the actual scheme `G[n]`.

This is the `killed_by` condition of `VasiuICM.PDivisibleGroup`, proved rather
than assumed. -/
lemma torsion_mulByN_self :
    (G.torsion n).mulByN n = (G.torsion n).hom ≫ (G.torsion n).one := by
  rw [← cancel_mono (G.torsionIncl n), torsion_mulByN_comp_torsionIncl,
    Category.assoc, torsion_one_comp_torsionIncl]
  exact G.torsionIncl_comp_mulByN n

end CommGroupSchemeOver

end VasiuICM
