import RequestProject.Concrete.AffineGroupProduct

/-!
# Scheme maps built from represented affine-group multiplication

An affine-group morphism is represented by a bialgebra homomorphism, but the
multiplication map `G × G → G` is generally only a morphism of schemes: it is
not a group homomorphism when `G` is noncommutative.  This file records the
correct coordinate-algebra carrier and constructs products of arbitrary
scheme maps using the Hopf comultiplication.

This is the operation needed to define the SGA 3 big-cell morphism
`U⁻ × T × U⁺ → G` from the three represented factor maps.
-/

namespace VasiuICM

universe u v w x y

open TensorProduct

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- A morphism of the underlying represented affine schemes `X → Y`, written
contravariantly on coordinate algebras.  It need not preserve group laws. -/
protected abbrev SchemeHom (X : AffineGroupHopf.{u, v} k)
    (Y : AffineGroupHopf.{u, w} k) : Type (max v w) :=
  Y.Coord →ₐ[k] X.Coord

/-- Forget that an affine-group morphism preserves the Hopf operations. -/
def Hom.toSchemeHom {X : AffineGroupHopf.{u, v} k}
    {Y : AffineGroupHopf.{u, w} k} (f : AffineGroupHopf.Hom X Y) :
    AffineGroupHopf.SchemeHom X Y :=
  f

/-- The multiplication morphism `G × G → G`, represented by the
comultiplication of `O(G)`. -/
noncomputable def multiplication (G : AffineGroupHopf.{u, v} k) :
    AffineGroupHopf.SchemeHom (prod G G) G :=
  G.comulAlgHom

/-- Given scheme maps `f : X → G` and `g : Y → G`, multiply them to obtain
the scheme map `X × Y → G`.  On coordinate algebras this is
`Δ_G` followed by `f⁺ ⊗ g⁺`. -/
noncomputable def multiplyMaps
    {G : AffineGroupHopf.{u, v} k}
    {X : AffineGroupHopf.{u, w} k}
    {Y : AffineGroupHopf.{u, x} k}
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G) :
    AffineGroupHopf.SchemeHom (prod X Y) G :=
  (Algebra.TensorProduct.map f g).comp G.comulAlgHom

@[simp]
theorem multiplyMaps_apply
    {G : AffineGroupHopf.{u, v} k}
    {X : AffineGroupHopf.{u, w} k}
    {Y : AffineGroupHopf.{u, x} k}
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G) (a : G.Coord) :
    multiplyMaps f g a =
      Algebra.TensorProduct.map f g (G.comulAlgHom a) := rfl

/-- The three-fold product `f·g·h : X × (Y × Z) → G`, with the
parenthesization used by the represented big-cell domain. -/
noncomputable def multiplyThreeMaps
    {G : AffineGroupHopf.{u, v} k}
    {X : AffineGroupHopf.{u, w} k}
    {Y : AffineGroupHopf.{u, x} k}
    {Z : AffineGroupHopf.{u, y} k}
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G)
    (h : AffineGroupHopf.SchemeHom Z G) :
    AffineGroupHopf.SchemeHom (prod X (prod Y Z)) G :=
  multiplyMaps f (multiplyMaps g h)

/-- Equality of the three represented factors implies equality of the actual
three-fold multiplication maps.  This is a congruence theorem, not an
external big-cell assumption. -/
theorem multiplyThreeMaps_congr
    {G : AffineGroupHopf.{u, v} k}
    {X : AffineGroupHopf.{u, w} k}
    {Y : AffineGroupHopf.{u, x} k}
    {Z : AffineGroupHopf.{u, y} k}
    {f₁ f₂ : AffineGroupHopf.SchemeHom X G}
    {g₁ g₂ : AffineGroupHopf.SchemeHom Y G}
    {h₁ h₂ : AffineGroupHopf.SchemeHom Z G}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂) :
    multiplyThreeMaps f₁ g₁ h₁ = multiplyThreeMaps f₂ g₂ h₂ := by
  subst hf
  subst hg
  subst hh
  rfl

/-! ## Ordered products of one-parameter subgroups -/

/-- Multiply an ordered finite family of scheme maps `U → G`.  The domain is
the recursively represented power `U^m`; for the empty family the map is the
identity section `Spec k → G`, and the successor case multiplies the head
with the recursively ordered tail.

For a root system this is the actual ordered-product map used for `U⁺` or
`U⁻`.  It is intentionally a `SchemeHom`, since root subgroups need not
commute and their ordered product is not generally a group homomorphism. -/
noncomputable def orderedProductMaps
    (G : AffineGroupHopf.{u, v} k) (U : AffineGroupHopf.{u, u} k) :
    (m : ℕ) → (Fin m → AffineGroupHopf.SchemeHom U G) →
      AffineGroupHopf.SchemeHom (pow U m) G
  | 0, _ => G.counitAlgHom
  | m + 1, f => multiplyMaps (f 0)
      (orderedProductMaps G U m (fun i => f i.succ))

@[simp]
theorem orderedProductMaps_zero
    (G : AffineGroupHopf.{u, v} k) (U : AffineGroupHopf.{u, u} k)
    (f : Fin 0 → AffineGroupHopf.SchemeHom U G) :
    orderedProductMaps G U 0 f = G.counitAlgHom := rfl

@[simp]
theorem orderedProductMaps_succ
    (G : AffineGroupHopf.{u, v} k) (U : AffineGroupHopf.{u, u} k)
    (m : ℕ) (f : Fin (m + 1) → AffineGroupHopf.SchemeHom U G) :
    orderedProductMaps G U (m + 1) f =
      multiplyMaps (f 0) (orderedProductMaps G U m (fun i => f i.succ)) := rfl

/-- Pointwise equality of an ordered family gives equality of its actual
ordered-product coordinate maps. -/
theorem orderedProductMaps_congr
    (G : AffineGroupHopf.{u, v} k) (U : AffineGroupHopf.{u, u} k)
    {m : ℕ} {f g : Fin m → AffineGroupHopf.SchemeHom U G}
    (h : ∀ i, f i = g i) :
    orderedProductMaps G U m f = orderedProductMaps G U m g :=
  congrArg (orderedProductMaps G U m) (funext h)

end AffineGroupHopf
end VasiuICM
