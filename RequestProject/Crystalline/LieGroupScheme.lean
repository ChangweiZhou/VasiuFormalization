import RequestProject.Crystalline.LieAlgebraAffine
import RequestProject.Crystalline.DieudonneCrystalBoundaries

/-!
# The affine coordinate-ring `Lie` of a group scheme over an affine base

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the Frobenius crystal attached to an
  abelian scheme (or to its `p`-divisible group) is *the dual of the Lie algebra
  of the universal vector extension*.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I and IV.

## Round M-CRYS 5D: this construction is the AFFINE one

`RequestProject/Crystalline/LieAlgebraAffine.lean` builds `ω = I/I²` and
`Lie = ω^∨` for an augmented algebra.  This file attaches such an augmented
algebra to a commutative group scheme over an affine base `Spec R` — the ring
of **global sections** `Γ(G, O_G)`, augmented by the identity section.

That is a correct construction of Messing's `Lie` **only when `G` is affine**:
for a non-affine group scheme the global sections do not see the local
structure of `G` at the identity.  The universal vector extension `E(A)` of a
positive-dimensional abelian scheme — the object Va3 §5.2.2 actually takes
`Lie` of — is *not* affine, so this construction is **not** the source-facing
`Lie` of the project.

Accordingly, everything built from global sections now lives in the explicitly
named namespace `Va3.Lie.AffineCoords`, and the source-facing intrinsic Lie
functor is

```text
Va3.Lie.LieTangent   (RequestProject/Crystalline/LieTangent.lean)
```

defined at the identity by dual numbers, with no affineness hypothesis.

## Main declarations

* `Va3.Lie.AffineCoords.coordAug` — the ring of global sections of `G` as an
  augmented `R`-algebra.
* `Va3.Lie.AffineCoords.omegaOfCoordinateRing`,
  `Va3.Lie.AffineCoords.lieOfCoordinateRing` — `ω(G)` and `Lie(G)` computed
  from the coordinate ring; correct for affine `G` only.
* `Va3.Lie.AffineCoords.lieOfCoordinateRingMap`,
  `Va3.Lie.AffineCoords.lieOfCoordinateRingCongr` — functoriality.
* `Va3.Lie.omegaOfAffine`, `Va3.Lie.lieOfAffine` — the **gated** forms, which
  require an `IsAffine G.carrier` instance.
* `Va3.Lie.isAffine_affineSpaceGroup`, `Va3.Lie.isAffine_of_isVectorGroup`,
  `Va3.Lie.isAffine_of_isFiniteLocallyFree` — the affineness theorems that are
  actually proved.
-/

universe u

open CategoryTheory AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie

/-! ## The coordinate-ring construction (affine case only) -/

namespace AffineCoords

variable (R : CommRingCat.{u})

/-- The `R`-algebra structure on the global sections of a scheme over
`Spec R`. -/
def coordAlgebra (G : CommGroupSchemeOver (Spec R)) : Algebra R Γ(G.carrier, ⊤) :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso R).inv ≫ G.hom.appTop).hom

/-- **The coordinate ring of a commutative group scheme over an affine base, as
an augmented algebra.**

The algebra is the ring of global sections `Γ(G, O_G)` — which is *the*
coordinate ring exactly when `G` is affine — the `R`-algebra structure comes
from the structure morphism `G → Spec R`, and the augmentation is restriction
along the identity section `e : Spec R → G`.  For affine `G` this is the datum
from which Messing's `ω = e^*Ω¹` and `Lie` are computed; for non-affine `G` it
is not (round M-CRYS 5D, §2). -/
def coordAug (G : CommGroupSchemeOver (Spec R)) : AugmentedAlgebra.{u, u} R :=
  letI := coordAlgebra R G
  { carrier := Γ(G.carrier, ⊤)
    aug :=
      { __ := (G.one.appTop ≫ (Scheme.ΓSpecIso R).hom).hom
        commutes' := fun r => by
          have key : (Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appTop G.hom
              ≫ Scheme.Hom.appTop G.one ≫ (Scheme.ΓSpecIso R).hom = 𝟙 R := by
            rw [← Category.assoc (Scheme.Hom.appTop G.hom), ← Scheme.Hom.comp_appTop,
              G.one_hom]
            simp
          simpa using! congrArg (fun m : R ⟶ R => m.hom r) key } }

/-- **The module of invariant differentials of an affine group scheme over an
affine base**, computed from the coordinate ring: `ω(G) = I/I²` for `I` the
ideal of the identity section. -/
abbrev omegaOfCoordinateRing (G : CommGroupSchemeOver (Spec R)) : Type u :=
  (coordAug R G).omega

/-- **The coordinate-ring Lie algebra** `Lie(G) = ω(G)^∨`; Messing's `Lie` for
affine `G`.  The source-facing, affineness-free construction is
`Va3.Lie.LieTangent`. -/
abbrev lieOfCoordinateRing (G : CommGroupSchemeOver (Spec R)) : Type u :=
  (coordAug R G).lieAlg

variable {R}
variable {G H : CommGroupSchemeOver (Spec R)}

/-- **Functoriality on coordinate rings.**  A homomorphism `G ⟶ H` of group
schemes over `Spec R` induces a morphism `coordAug H ⟶ coordAug G` of augmented
algebras. -/
def coordAugMap (f : GroupSchemeHomOver G H) :
    AugmentedAlgebra.Hom (coordAug R H) (coordAug R G) :=
  letI := coordAlgebra R G
  letI := coordAlgebra R H
  { toAlgHom :=
      { __ := (f.toHom.appTop).hom
        commutes' := fun r => by
          have key : (Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appTop H.hom
              ≫ Scheme.Hom.appTop f.toHom
              = (Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appTop G.hom := by
            rw [← Scheme.Hom.comp_appTop, f.hom_over]
          simpa using! congrArg (fun m : R ⟶ Γ(G.carrier, ⊤) => m.hom r) key }
    aug_comp := fun a => by
      have key : Scheme.Hom.appTop f.toHom ≫ Scheme.Hom.appTop G.one
            ≫ (Scheme.ΓSpecIso R).hom
          = Scheme.Hom.appTop H.one ≫ (Scheme.ΓSpecIso R).hom := by
        rw [← Category.assoc (Scheme.Hom.appTop f.toHom), ← Scheme.Hom.comp_appTop,
          f.map_one]
      simpa using! congrArg (fun m : Γ(H.carrier, ⊤) ⟶ R => m.hom a) key }

/-- **Functoriality of `ω`** (contravariant in the group scheme). -/
def omegaOfCoordinateRingMap (f : GroupSchemeHomOver G H) :
    omegaOfCoordinateRing R H →ₗ[R] omegaOfCoordinateRing R G :=
  AugmentedAlgebra.omegaMap (coordAugMap f)

/-- **Functoriality of the coordinate-ring `Lie`** (covariant in the group
scheme), as in Messing, LNM 264, Ch. I. -/
def lieOfCoordinateRingMap (f : GroupSchemeHomOver G H) :
    lieOfCoordinateRing R G →ₗ[R] lieOfCoordinateRing R H :=
  AugmentedAlgebra.lieMap (coordAugMap f)

/-- **Isomorphic group schemes have isomorphic modules of invariant
differentials.** -/
def omegaOfCoordinateRingCongr (e : GroupSchemeIsoOver G H) :
    omegaOfCoordinateRing R H ≃ₗ[R] omegaOfCoordinateRing R G :=
  AugmentedAlgebra.omegaCongr (coordAugMap e.toGroupSchemeHomOver)
    (coordAugMap e.symm.toGroupSchemeHomOver)
    (fun a => by
      have key : Scheme.Hom.appTop e.toHom ≫ Scheme.Hom.appTop (inv e.toHom) = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id]
        simp
      exact congrArg (fun m : Γ(H.carrier, ⊤) ⟶ Γ(H.carrier, ⊤) => m.hom a) key)
    (fun b => by
      have key : Scheme.Hom.appTop (inv e.toHom) ≫ Scheme.Hom.appTop e.toHom = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id]
        simp
      exact congrArg (fun m : Γ(G.carrier, ⊤) ⟶ Γ(G.carrier, ⊤) => m.hom b) key)

/-- **Isomorphic group schemes have isomorphic coordinate-ring Lie
algebras.** -/
def lieOfCoordinateRingCongr (e : GroupSchemeIsoOver G H) :
    lieOfCoordinateRing R G ≃ₗ[R] lieOfCoordinateRing R H :=
  (omegaOfCoordinateRingCongr e).dualMap

end AffineCoords

/-! ## Affineness is load-bearing for the coordinate-ring construction

`AffineCoords.coordAug` is built from the ring of **global sections**
`Γ(G, O_G)`, augmented by the identity section.  That ring is the coordinate
ring of `G`, and `I/I² = ω(G)`, `Lie(G) = ω(G)^∨` the invariant differentials
and the Lie algebra Messing uses, exactly when `G` is **affine** over the
affine base `Spec R`.

The declarations of this section therefore expose the *gated* form
`lieOfAffine`, which cannot be applied without an `IsAffine G.carrier`
instance, together with the two affineness theorems that are actually
available:

* a vector group `V(O_S^n)` over an affine base is affine;
* a finite locally free group scheme over an affine base is affine (the finite
  levels `G[p^n]` of a `p`-divisible group).

Affineness of the total space of a universal vector extension is *not* proved
and — since round M-CRYS 5D — is *not required* anywhere on the source-facing
path: the carrier `Va3.Dieudonne.Messing.dMessing` is now built from the
intrinsic `Va3.Lie.LieTangent`.
-/

section Affine

/-- **`ω` of an affine group scheme over an affine base.**

The gated form of `AffineCoords.omegaOfCoordinateRing`: it can only be formed
for a group scheme whose carrier is an actual affine scheme, which is the
situation in which the global sections `Γ(G, O_G)` are the coordinate ring of
`G`. -/
abbrev omegaOfAffine (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R))
    [IsAffine G.carrier] : Type u :=
  AffineCoords.omegaOfCoordinateRing R G

/-- **`Lie` of an affine group scheme over an affine base** (Messing, LNM 264,
Ch. I).

The gated form of `AffineCoords.lieOfCoordinateRing`.  It is retained for
affine examples and for the comparison theorem with the intrinsic tangent Lie
algebra; it is **not** the source-facing `Lie` of Va3 §5.2.2 (round M-CRYS 5D,
§2). -/
abbrev lieOfAffine (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R))
    [IsAffine G.carrier] : Type u :=
  AffineCoords.lieOfCoordinateRing R G

/-- **Vector groups over an affine base are affine** (proved):
`V(O_S^n) = 𝔸(n; Spec R) = Spec R[x_1, …, x_n]`. -/
instance isAffine_affineSpaceGroup (R : CommRingCat.{u}) (n : Type u) [Finite n] :
    IsAffine (VectorGroup.affineSpaceGroup n (Spec R)).carrier :=
  inferInstanceAs (IsAffine (AffineSpace n (Spec R)))

/-- **A vector group over an affine base is affine** (proved), for the intrinsic
class `VasiuICM.IsVectorGroup`: an isomorphism of group schemes is in
particular an isomorphism of carriers, and affineness transports along it. -/
theorem isAffine_of_isVectorGroup {R : CommRingCat.{u}} {G : CommGroupSchemeOver (Spec R)}
    (hG : IsVectorGroup G) : IsAffine G.carrier := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  haveI := hn
  exact IsAffine.of_isIso e.toHom

/-- **A finite locally free group scheme over an affine base is affine**
(proved): a finite morphism is affine, and the source of an affine morphism
with affine target is affine.  This applies to the actual finite levels
`G[p^n]` of a `p`-divisible group over `Spec R`
(`VasiuICM.PDivisibleGroup.finiteLocallyFree`). -/
theorem isAffine_of_isFiniteLocallyFree {R : CommRingCat.{u}} {G : CommGroupSchemeOver (Spec R)}
    (hG : IsFiniteLocallyFreeMorphism G.hom) : IsAffine G.carrier := by
  haveI := hG.1
  exact isAffine_of_isAffineHom G.hom

/-- **Functoriality of the gated `Lie`** (covariant), available only between
group schemes that are actually affine. -/
def lieOfAffineMap {R : CommRingCat.{u}} {G H : CommGroupSchemeOver (Spec R)}
    [IsAffine G.carrier] [IsAffine H.carrier] (f : GroupSchemeHomOver G H) :
    lieOfAffine R G →ₗ[R] lieOfAffine R H :=
  AffineCoords.lieOfCoordinateRingMap f

/-- **Isomorphic affine group schemes have isomorphic Lie algebras**, in the
gated form. -/
def lieOfAffineCongr {R : CommRingCat.{u}} {G H : CommGroupSchemeOver (Spec R)}
    [IsAffine G.carrier] [IsAffine H.carrier] (e : GroupSchemeIsoOver G H) :
    lieOfAffine R G ≃ₗ[R] lieOfAffine R H :=
  AffineCoords.lieOfCoordinateRingCongr e

end Affine

end Lie
end Va3
