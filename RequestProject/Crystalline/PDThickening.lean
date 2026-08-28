import Mathlib
import RequestProject.Crystalline.WittTruncated

/-!
# PD thickenings and the crystalline test category

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 5.2.2 defines the objects it uses as "the evaluation at the thickening
  attached naturally to the closed embedding `Spec(V/pV) ↪ Spec(R_e)` of the
  Frobenius crystal over `V/pV`".  So the test objects are: a closed immersion
  of the base `U` into a thickening `T`, with a divided power structure on the
  ideal of the immersion, compatible with the divided powers of the base.
* Va3 5.2.1 supplies the divided powers `f_e^n/n!` on the ideal of such a
  thickening, and 5.2.3 the divided power hull of `I_θ ⊆ W(S_0)`.
* Va3 5.3.x uses that `Spec(\tilde R_e)` is "a projective limit of nilpotent
  thickenings", i.e. the relevant ideals are nilpotent.
* Va3 5.4.1 e) evaluates crystalline cohomology over `W(k)`.

This file gives the *source-minimal* affine model of the crystalline test
category: a base PD ring `(Λ, I, γ)` and, over it, objects

  `T ↠ U`, `J = ker(T ↠ U)`, `J` nilpotent, `γ_T` divided powers on `J`,
  `Λ → T` a divided power morphism `(Λ, I, γ) → (T, J, γ_T)`,

with morphisms the actual commuting squares of ring homomorphisms which are
divided power morphisms.  We do *not* construct the crystalline topos: what is
needed for M-CRYS 4 is precisely a category on which a crystal is a
module-valued functor with base change, and that is what is built here.

Note on the direction of arrows: objects are *rings*, so a morphism `X ⟶ Y`
here is a ring homomorphism `X.T → Y.T`; geometrically this is a morphism of
thickenings `Spec(Y.T) → Spec(X.T)`, i.e. the category defined below is the
opposite of the geometric one.  Crystals are then covariant module-valued
functors, which is the form used in M-CRYS 4.
-/

universe u v

namespace Va3
namespace Crystalline

open DividedPowers

variable (Λ : Type u) [CommRing Λ] (I : Ideal Λ) (γ : DividedPowers I)

/-- **A PD thickening over the base PD ring `(Λ, I, γ)`** (Va3 5.2.2).

The data are actual: a surjection of rings `proj : T ↠ U` (the closed immersion
`U ↪ T`), its actual kernel ideal `J`, actual nilpotence of `J`, actual divided
power operations on `J` (Mathlib's `DividedPowers`, whose fields are the PD
axioms as equalities), and actual compatibility with the divided powers of the
base, expressed as `algebraMap Λ T` being a divided power morphism. -/
structure PDThickening where
  /-- the thickening ring `T` -/
  T : Type u
  [ringT : CommRing T]
  [algT : Algebra Λ T]
  /-- the ring `U` of the closed subscheme -/
  U : Type u
  [ringU : CommRing U]
  /-- the closed immersion `U ↪ T`, as a surjection of rings `T ↠ U` -/
  proj : T →+* U
  proj_surjective : Function.Surjective proj
  /-- the ideal of the closed immersion -/
  J : Ideal T
  J_eq_ker : J = RingHom.ker proj
  /-- the actual divided power operations on `J` -/
  dp : DividedPowers J
  /-- the ideal of the thickening is nilpotent -/
  nilpotent : ∃ N : ℕ, J ^ N = ⊥
  /-- compatibility with the divided powers of the base -/
  compat : IsDPMorphism γ dp (algebraMap Λ T)

namespace PDThickening

attribute [instance] PDThickening.ringT PDThickening.algT PDThickening.ringU

variable {Λ I γ}

/-- The structural map of the base is a PD morphism, in particular `I·T ⊆ J`. -/
theorem base_ideal_le (X : PDThickening Λ I γ) :
    I.map (algebraMap Λ X.T) ≤ X.J := X.compat.ideal_comp

/-- **A morphism of PD thickenings** is an actual commuting square of ring
homomorphisms over the base which respects the divided power operations. -/
@[ext]
structure Hom (X Y : PDThickening Λ I γ) where
  /-- the map on thickenings -/
  mapT : X.T →+* Y.T
  /-- the induced map on the closed subschemes -/
  mapU : X.U →+* Y.U
  /-- the map is a map of `Λ`-algebras -/
  base_comp : mapT.comp (algebraMap Λ X.T) = algebraMap Λ Y.T
  /-- the square commutes -/
  square : Y.proj.comp mapT = mapU.comp X.proj
  /-- the map respects the divided power operations -/
  isDP : IsDPMorphism X.dp Y.dp mapT

/-- The identity morphism of a PD thickening (§8: identity PD thickening). -/
def Hom.id (X : PDThickening Λ I γ) : Hom X X where
  mapT := RingHom.id X.T
  mapU := RingHom.id X.U
  base_comp := by ext a; rfl
  square := by ext a; rfl
  isDP := ⟨by simp, fun a _ => rfl⟩

/-- Composition of morphisms of PD thickenings (§8: composition). -/
def Hom.comp {X Y Z : PDThickening Λ I γ} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  mapT := g.mapT.comp f.mapT
  mapU := g.mapU.comp f.mapU
  base_comp := by
    rw [RingHom.comp_assoc, f.base_comp, g.base_comp]
  square := by
    rw [← RingHom.comp_assoc, g.square, RingHom.comp_assoc, f.square, ← RingHom.comp_assoc]
  isDP := IsDPMorphism.comp _ g.isDP f.isDP

/-- **The crystalline test category.**  Objects are the PD thickenings over the
base PD ring `(Λ, I, γ)`, morphisms the commuting squares respecting the PD
operations.  This is the category on which a crystal is a compatible
module-valued functor. -/
instance category : CategoryTheory.Category.{u} (PDThickening Λ I γ) where
  Hom X Y := Hom X Y
  id X := Hom.id X
  comp f g := Hom.comp f g
  id_comp f := by
    ext1
    · exact RingHom.comp_id f.mapT
    · exact RingHom.comp_id f.mapU
  comp_id f := by
    ext1
    · exact RingHom.id_comp f.mapT
    · exact RingHom.id_comp f.mapU
  assoc f g h := by
    ext1
    · exact (RingHom.comp_assoc f.mapT g.mapT h.mapT).symm
    · exact (RingHom.comp_assoc f.mapU g.mapU h.mapU).symm

@[simp] lemma id_mapT (X : PDThickening Λ I γ) :
    (CategoryTheory.CategoryStruct.id X : Hom X X).mapT = RingHom.id X.T := rfl

@[simp] lemma comp_mapT {X Y Z : PDThickening Λ I γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (CategoryTheory.CategoryStruct.comp f g).mapT = g.mapT.comp f.mapT := rfl

@[simp] lemma id_mapU (X : PDThickening Λ I γ) :
    (CategoryTheory.CategoryStruct.id X : Hom X X).mapU = RingHom.id X.U := rfl

@[simp] lemma comp_mapU {X Y Z : PDThickening Λ I γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (CategoryTheory.CategoryStruct.comp f g).mapU = g.mapU.comp f.mapU := rfl

end PDThickening

section BaseChange

variable {Λ I γ}
variable {Λ' : Type u} [CommRing Λ'] {I' : Ideal Λ'} {γ' : DividedPowers I'}

/-- **Base change along a morphism of base PD rings** (§8).

If `u : (Λ, I, γ) → (Λ', I', γ')` is a divided power morphism, then every PD
thickening over `(Λ', I', γ')` is a PD thickening over `(Λ, I, γ)`.  This is the
functor used to compare the crystalline test categories over `W(k)` and over
its truncations `W_n(k)`. -/
def PDThickening.restrictBase (u : Λ →+* Λ') (hu : IsDPMorphism γ γ' u)
    (X : PDThickening Λ' I' γ') : PDThickening Λ I γ where
  T := X.T
  ringT := X.ringT
  algT := (((algebraMap Λ' X.T).comp u)).toAlgebra
  U := X.U
  ringU := X.ringU
  proj := X.proj
  proj_surjective := X.proj_surjective
  J := X.J
  J_eq_ker := X.J_eq_ker
  dp := X.dp
  nilpotent := X.nilpotent
  compat := IsDPMorphism.comp _ X.compat hu

end BaseChange

end Crystalline
end Va3
