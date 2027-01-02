import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Local
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

/-! # Bridge to Stacks finite locally free and faithfully flat section theorems

Only `RequestProject/Bridge/Stacks*.lean` files may directly import `StacksFrontier.*`.
This module re-exports verified finite locally free (Stacks Tag `02KA`, `01C6`) and
faithfully flat section-injectivity (Stacks Tag `02VW`, SGA 3 VIB 12.3) results from
`AxiomMath/Stacks` (`d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`) for Step 7
(`FiniteFlatGroupTruncation`).
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace VasiuICM.StacksBridge

/-- **Stacks Tag `02KA`.** A morphism of schemes is finite locally free iff it is affine and
the direct image of its structure sheaf is a finite locally free module. -/
theorem isFiniteLocallyFree_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    Stacks.Morphisms.IsFiniteLocallyFree f ↔
      IsAffineHom f ∧
        SheafOfModules.IsFiniteLocallyFree.{u, u, u}
          (Stacks.Morphisms.pushforwardStructureSheaf.{u} f) :=
  Stacks.Morphisms.isFiniteLocallyFree_iff f

/-- **Stacks Tag `02KA`.** A finite locally free morphism has rank `r` iff it is affine and
the direct image of its structure sheaf is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_iff {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r ↔
      IsAffineHom f ∧
        SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Stacks.Morphisms.pushforwardStructureSheaf.{u} f) r :=
  Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff f r

/-- Forgetting the rank of a finite locally free morphism of fixed rank `r`. -/
theorem isFiniteLocallyFree_of_rank {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r] :
    Stacks.Morphisms.IsFiniteLocallyFree f :=
  Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r

/-- **Stacks Tag `02KA` / `01C6`.** Pointwise trivialising-restrictions characterization of
finite local freeness for a morphism of schemes. -/
theorem isFiniteLocallyFree_iff_pointwise {X S : Scheme.{u}} (f : X ⟶ S) :
    Stacks.Morphisms.IsFiniteLocallyFree f ↔
      IsAffineHom f ∧
        Scheme.Modules.IsFiniteLocallyFree (Stacks.Morphisms.pushforwardStructureSheaf f) :=
  Stacks.Morphisms.isFiniteLocallyFree_iff_pointwise f

/-- `IsAffineHom` is Zariski local at the target. -/
theorem isAffineHom_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
  Stacks.Morphisms.isAffineHom_isZariskiLocalAtTarget

/-- **Stacks Tag `02VW`.** Every stalk map of a flat morphism of schemes is injective. -/
theorem stalkMap_injective_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x) :=
  f.stalkMap_injective_of_flat x

/-- **Stacks Tag `02VW`.** A flat surjective morphism is injective on sections over any open. -/
theorem app_injective_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [Surjective f] (U : Y.Opens) :
    Function.Injective (f.app U).hom :=
  f.app_injective_of_flat_of_surjective U

/-- **Stacks Tag `02VW`, SGA 3 VIB 12.3.** A flat surjective morphism is injective on global
sections. -/
theorem appTop_injective_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [Surjective f] :
    Function.Injective f.appTop.hom :=
  f.appTop_injective_of_flat_of_surjective

/-- **Stacks Tag `02VW`.** Sections over an open of `T` agreeing after pullback along a
jointly surjective family of flat morphisms are equal. -/
theorem section_ext_of_flat_of_jointlySurjective {T : Scheme.{u}} {ι : Type*}
    {V : ι → Scheme.{u}} (π : ∀ i, V i ⟶ T) (hflat : ∀ i, Flat (π i))
    (hsurj : ∀ t : T, ∃ i, ∃ y : V i, π i y = t) (U : T.Opens) {s t : Γ(T, U)}
    (h : ∀ i, ((π i).app U).hom s = ((π i).app U).hom t) :
    s = t :=
  Scheme.section_ext_of_flat_of_jointlySurjective π hflat hsurj U h

end VasiuICM.StacksBridge

#print axioms VasiuICM.StacksBridge.isFiniteLocallyFree_iff
#print axioms VasiuICM.StacksBridge.isFiniteLocallyFreeOfRank_iff
#print axioms VasiuICM.StacksBridge.isFiniteLocallyFree_of_rank
#print axioms VasiuICM.StacksBridge.isFiniteLocallyFree_iff_pointwise
#print axioms VasiuICM.StacksBridge.isAffineHom_isZariskiLocalAtTarget
#print axioms VasiuICM.StacksBridge.stalkMap_injective_of_flat
#print axioms VasiuICM.StacksBridge.app_injective_of_flat_of_surjective
#print axioms VasiuICM.StacksBridge.appTop_injective_of_flat_of_surjective
#print axioms VasiuICM.StacksBridge.section_ext_of_flat_of_jointlySurjective
