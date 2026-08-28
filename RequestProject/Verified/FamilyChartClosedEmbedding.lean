import RequestProject.Verified.FamilyChartHopfAlgebra
import RequestProject.Verified.FamilyChartAmbientMilnor
import RequestProject.Verified.HopfIdealKernel
import RequestProject.Concrete.AffineClosedSubgroup

/-!
# From componentwise closed embeddings to a global closed embedding

Let `E = Equalizer B Q rl rr` be the `n`-chart coordinate equalizer of a
family of charts `V(I i)` of `Spec R`, and let `A` be an ambient Hopf algebra
over `R` equipped with chart quotient maps `p i : A →ₐ[R] B i` — that is, with
a closed embedding of each chart group into the chart base change of the
ambient group.

This file proves that such componentwise closed embeddings assemble into a
**global** closed embedding: the ambient coordinate map `φ : A →ₐ[R] E` of
`FamilyChartEqualizer.ambientMap` intertwines all three Hopf operations, so
once it is surjective its kernel is a Hopf ideal of `A` and

```
A ⧸ ker φ ≃ₐ[R] E
```

identifies the descended coordinate algebra with the quotient of the ambient
coordinate algebra by an actual Hopf ideal.  In affine-group language, the
group descended from the charts is a closed subgroup of the ambient group.

The three compatibilities of `p` are stated as named predicates:

* `AmbientCounitCompatibility` — each `p i` matches the chart counit with the
  reduction of the ambient counit;
* `AmbientAntipodeCompatibility` — each `p i` intertwines the antipodes;
* `AmbientComulCompatibility` — each `p i` intertwines the comultiplications,
  read through the chart evaluation of the global tensor square.

Nothing here assumes a Hopf structure on `E` as an input: the intertwining
statements are proved for the *descended* operations
(`hopfCounit`, `hopfComul`, `hopfAntipode`), and the Hopf ideal is produced by
`HopfIdeal.kerOfSurjectiveAlgHom`, which needs no Hopf structure on the
target.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

open FamilyIdealQuotientEqualizer

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

section AmbientGroup

variable (R : Type u) [CommRing R] (A : Type w) [CommRing A] [HopfAlgebra R A]
variable [Algebra.FiniteType R A]

/-- The ambient affine group attached to an ambient coordinate Hopf algebra. -/
def ambientAffineGroup : AffineGroupHopf.{u, w} R where
  Coord := A

@[simp]
theorem ambientAffineGroup_Coord : (ambientAffineGroup R A).Coord = A := rfl

end AmbientGroup

section QuotientTensorComparison

variable (R : Type u) [CommRing R]

/-- Two-step transport of a tensor square: if `v ∘ u = f` then mapping a
tensor through `u` and then `v` is mapping it through `f`. -/
theorem map_map_of_comp_eq {A D C : Type w} [AddCommGroup A] [Module R A]
    [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    (u : A →ₗ[R] D) (v : D →ₗ[R] C) (f : A →ₗ[R] C) (h : v ∘ₗ u = f)
    (z : A ⊗[R] A) :
    TensorProduct.map v v (TensorProduct.map u u z) = TensorProduct.map f f z := by
  have h1 : TensorProduct.map (v ∘ₗ u) (v ∘ₗ u) z = TensorProduct.map f f z := by
    rw [h]
  rwa [TensorProduct.map_comp, LinearMap.comp_apply] at h1

end QuotientTensorComparison

section ClosedEmbedding

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
variable [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

local notation "𝔈" => Equalizer B Q rl rr

local notation "TE" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr)

variable {A : Type w} [CommRing A] [HopfAlgebra R A]
variable (p : ∀ i, A →ₐ[R] B i)

/-! ## Joint injectivity of the chart reductions of the base -/

omit [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
  [∀ i, IsScalarTower R (R ⧸ I i) (B i)] [∀ i j, CommRing (Q i j)]
  [∀ i j, Algebra R (Q i j)] in
/-- Over an exhaustive closed cover the chart reductions of the base ring are
jointly injective. -/
theorem eq_of_forall_mk_eq (hbot : (⨅ i, I i) = ⊥) {r s : R}
    (h : ∀ i, Ideal.Quotient.mk (I i) r = Ideal.Quotient.mk (I i) s) : r = s := by
  have hmem : r - s ∈ ⨅ i, I i :=
    (Submodule.mem_iInf _).2 fun i => Ideal.Quotient.eq.mp (h i)
  rw [hbot] at hmem
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)

/-! ## The compatibilities of an ambient closed embedding -/

/-- The chart quotient maps match the chart counits with the reduction of the
ambient counit. -/
def AmbientCounitCompatibility : Prop :=
  ∀ (i : ι) (a : A), chartCounit I B i (p i a) =
    Ideal.Quotient.mk (I i) (Coalgebra.counit (R := R) a)

/-- The chart quotient maps intertwine the ambient antipode with the chart
antipodes. -/
def AmbientAntipodeCompatibility : Prop :=
  ∀ (i : ι) (a : A), chartAntipode I B i (p i a) = p i (HopfAlgebra.antipode R a)

variable {B Q rl rr p}

/-- The chart quotient maps intertwine the ambient comultiplication with the
chart comultiplications, read through the chart evaluation of the global
tensor square. -/
def AmbientComulCompatibility (hcompat : AmbientCompatibility B Q rl rr p) : Prop :=
  ∀ (i : ι) (a : A), chartComul I B i (p i a) =
    TE i (TensorProduct.map (ambientMap hcompat).toLinearMap
      (ambientMap hcompat).toLinearMap (Coalgebra.comul (R := R) a))

/-- Chart evaluation of the ambient map on a pure tensor. -/
@[simp]
theorem tensorEvaluation_map_ambientMap (hcompat : AmbientCompatibility B Q rl rr p)
    (i : ι) (x y : A) :
    TE i (TensorProduct.map (ambientMap hcompat).toLinearMap
        (ambientMap hcompat).toLinearMap (x ⊗ₜ[R] y)) =
      p i x ⊗ₜ[R ⧸ I i] p i y := by
  rw [TensorProduct.map_tmul, CrossBaseTensorDescent.tensorEvaluation_tmul]
  rfl

variable (B Q rl rr)

/-! ## The ambient map intertwines the descended operations -/

section Counit

variable (counitOverlap : ∀ i j, Q i j → R ⧸ (I i ⊔ I j))
variable (hcounitLeft : ∀ (i j : ι) (b : B i),
  counitOverlap i j (rl i j b) = toOverlapLeft I i j (chartCounit I B i b))
variable (hcounitRight : ∀ (i j : ι) (b : B j),
  counitOverlap i j (rr i j b) = toOverlapRight I i j (chartCounit I B j b))
variable [Fintype ι]
variable (hbot : (⨅ i, I i) = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))

include hbot in
/-- **The ambient map intertwines the counits.** -/
theorem hopfCounit_ambientMap (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p) (a : A) :
    hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist
        (ambientMap hcompat a) = Coalgebra.counit (R := R) a := by
  refine eq_of_forall_mk_eq I hbot fun i => ?_
  rw [mk_hopfCounit]
  exact hcounitAmb i a

end Counit

section Antipode

variable (antipodeOverlap : ∀ i j, Q i j → Q i j)
variable (hantipodeLeft : ∀ (i j : ι) (b : B i),
  rl i j (chartAntipode I B i b) = antipodeOverlap i j (rl i j b))
variable (hantipodeRight : ∀ (i j : ι) (b : B j),
  rr i j (chartAntipode I B j b) = antipodeOverlap i j (rr i j b))

/-- **The ambient map intertwines the antipodes.** -/
theorem hopfAntipode_ambientMap (hcompat : AmbientCompatibility B Q rl rr p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p) (a : A) :
    hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        (ambientMap hcompat a) = ambientMap hcompat (HopfAlgebra.antipode R a) := by
  refine ext_of_forall_evaluate B Q rl rr fun i => ?_
  show (hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
      (ambientMap hcompat a)).1 i = p i (HopfAlgebra.antipode R a)
  rw [evaluate_hopfAntipode]
  exact hantipodeAmb i a

end Antipode

section Comul

variable (hΔ : ComulEffectivity I B Q rl rr (chartComul I B))

/-- **The ambient map intertwines the comultiplications.** -/
theorem hopfComul_ambientMap (hcompat : AmbientCompatibility B Q rl rr p)
    (hcomulAmb : AmbientComulCompatibility I hcompat) (a : A) :
    hopfComul I B Q rl rr hΔ (ambientMap hcompat a) =
      TensorProduct.map (ambientMap hcompat).toLinearMap
        (ambientMap hcompat).toLinearMap (Coalgebra.comul (R := R) a) :=
  (descendedComul_unique I B Q rl rr (chartComul I B) hΔ (ambientMap hcompat a)
    (TensorProduct.map (ambientMap hcompat).toLinearMap
      (ambientMap hcompat).toLinearMap (Coalgebra.comul (R := R) a))
    fun i => (hcomulAmb i a).symm).symm

end Comul

/-! ## The global closed embedding -/

section GlobalEmbedding

variable (antipodeOverlap : ∀ i j, Q i j → Q i j)
variable (hantipodeLeft : ∀ (i j : ι) (b : B i),
  rl i j (chartAntipode I B i b) = antipodeOverlap i j (rl i j b))
variable (hantipodeRight : ∀ (i j : ι) (b : B j),
  rr i j (chartAntipode I B j b) = antipodeOverlap i j (rr i j b))
variable (counitOverlap : ∀ i j, Q i j → R ⧸ (I i ⊔ I j))
variable (hcounitLeft : ∀ (i j : ι) (b : B i),
  counitOverlap i j (rl i j b) = toOverlapLeft I i j (chartCounit I B i b))
variable (hcounitRight : ∀ (i j : ι) (b : B j),
  counitOverlap i j (rr i j b) = toOverlapRight I i j (chartCounit I B j b))
variable [Fintype ι]
variable (hbot : (⨅ i, I i) = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
variable (hΔ : ComulEffectivity I B Q rl rr (chartComul I B))

include hbot hdist hcounitLeft hcounitRight hantipodeLeft hantipodeRight hΔ in
/-- **The kernel of a surjective ambient coordinate map is a Hopf ideal.**

This is the componentwise-to-global closed embedding step: chart quotient
maps compatible with the chart Hopf structures cut out an actual Hopf ideal
of the ambient coordinate algebra. -/
noncomputable def ambientHopfIdeal
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) :
    HopfIdeal R A :=
  HopfIdeal.kerOfSurjectiveAlgHom (ambientMap hcompat) hsurj
    (fun a ha => by
      have h := hopfCounit_ambientMap I B Q rl rr counitOverlap hcounitLeft hcounitRight
        hbot hdist hcompat hcounitAmb a
      rw [show ambientMap hcompat a = 0 from ha, map_zero] at h
      exact h.symm)
    (fun a ha => by
      have h := hopfComul_ambientMap I B Q rl rr hΔ hcompat hcomulAmb a
      rw [show ambientMap hcompat a = 0 from ha, map_zero] at h
      exact h.symm)
    (fun a ha => by
      have h := hopfAntipode_ambientMap I B Q rl rr antipodeOverlap hantipodeLeft
        hantipodeRight hcompat hantipodeAmb a
      rw [show ambientMap hcompat a = 0 from ha, map_zero] at h
      exact h.symm)

@[simp]
theorem ambientHopfIdeal_toIdeal
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) :
    (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).toIdeal =
      RingHom.ker (ambientMap hcompat).toRingHom := rfl

/-- **The global closed embedding.**  The coordinate equalizer of the charts
is the quotient of the ambient coordinate algebra by an actual Hopf ideal. -/
noncomputable def ambientQuotientEquiv
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) :
    (A ⧸ (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).toIdeal) ≃ₐ[R] 𝔈 :=
  Ideal.quotientKerAlgEquivOfSurjective (f := ambientMap hcompat) hsurj

@[simp]
theorem ambientQuotientEquiv_mk
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) (a : A) :
    ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj
        ((ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj).mkAlgHom a) =
      ambientMap hcompat a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk hsurj a

/-- The global closed embedding identifies the descended counit with the
counit of the quotient Hopf algebra. -/
theorem hopfCounit_ambientQuotientEquiv
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat))
    (x : A ⧸ (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
      counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
      hantipodeAmb hcomulAmb hsurj).toIdeal) :
    hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist
        (ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj x) =
      (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).counitQuot x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show (Ideal.Quotient.mk _ a) =
      (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).mkAlgHom a from rfl,
    ambientQuotientEquiv_mk, HopfIdeal.counitQuot_mk]
  exact hopfCounit_ambientMap I B Q rl rr counitOverlap hcounitLeft hcounitRight
    hbot hdist hcompat hcounitAmb a

/-- The global closed embedding identifies the descended antipode with the
antipode of the quotient Hopf algebra. -/
theorem hopfAntipode_ambientQuotientEquiv
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat))
    (x : A ⧸ (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
      counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
      hantipodeAmb hcomulAmb hsurj).toIdeal) :
    hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        (ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj x) =
      ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj
        ((ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj).antipodeQuot x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show (Ideal.Quotient.mk _ a) =
      (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).mkAlgHom a from rfl,
    ambientQuotientEquiv_mk, HopfIdeal.antipodeQuot_mk, ambientQuotientEquiv_mk]
  exact hopfAntipode_ambientMap I B Q rl rr antipodeOverlap hantipodeLeft
    hantipodeRight hcompat hantipodeAmb a

/-- The global closed embedding identifies the descended comultiplication with
the comultiplication of the quotient Hopf algebra. -/
theorem hopfComul_ambientQuotientEquiv
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat))
    (x : A ⧸ (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
      counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
      hantipodeAmb hcomulAmb hsurj).toIdeal) :
    hopfComul I B Q rl rr hΔ
        (ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj x) =
      TensorProduct.map
        (ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj).toLinearMap
        (ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj).toLinearMap
        ((ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
          counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
          hantipodeAmb hcomulAmb hsurj).comulQuot x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show (Ideal.Quotient.mk _ a) =
      (ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).mkAlgHom a from rfl,
    HopfIdeal.comulQuot_mk, ambientQuotientEquiv_mk,
    hopfComul_ambientMap I B Q rl rr hΔ hcompat hcomulAmb a]
  set J := ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
    hantipodeAmb hcomulAmb hsurj with hJ
  set e := ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
    hantipodeAmb hcomulAmb hsurj with he
  have hmk : ∀ b : A, e (J.mkAlgHom b) = ambientMap hcompat b := fun b =>
    ambientQuotientEquiv_mk I B Q rl rr antipodeOverlap hantipodeLeft
      hantipodeRight counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat
      hcounitAmb hantipodeAmb hcomulAmb hsurj b
  have hz : ∀ z : A ⊗[R] A,
      TensorProduct.map e.toLinearMap e.toLinearMap
          (TensorProduct.map J.mkLin J.mkLin z) =
        TensorProduct.map (ambientMap hcompat).toLinearMap
          (ambientMap hcompat).toLinearMap z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul u v =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
        exact congrArg₂ (· ⊗ₜ[R] ·) (hmk u) (hmk v)
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  exact (hz (Coalgebra.comul (R := R) a)).symm

/-! ### The affine-group form -/

variable [Algebra.FiniteType R A]

/-- **The descended group is a closed subgroup of the ambient group.** -/
noncomputable def descendedClosedSubgroup
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) :
    (ambientAffineGroup R A).ClosedSubgroup :=
  ⟨ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
    hantipodeAmb hcomulAmb hsurj⟩

/-- The coordinate algebra of that closed subgroup is the coordinate
equalizer of the charts. -/
noncomputable def descendedClosedSubgroupCoordEquiv
    (hcompat : AmbientCompatibility B Q rl rr p)
    (hcounitAmb : AmbientCounitCompatibility I B p)
    (hantipodeAmb : AmbientAntipodeCompatibility I B p)
    (hcomulAmb : AmbientComulCompatibility I hcompat)
    (hsurj : Function.Surjective (ambientMap hcompat)) :
    (descendedClosedSubgroup I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
        counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
        hantipodeAmb hcomulAmb hsurj).toAffineGroup.Coord ≃ₐ[R] 𝔈 :=
  ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ hcompat hcounitAmb
    hantipodeAmb hcomulAmb hsurj

/-! ### From an ambient Milnor datum -/

section MilnorDatum

variable [DecidableEq ι]

include hbot hdist hcounitLeft hcounitRight hantipodeLeft hantipodeRight hΔ in
/-- **The Hopf ideal cut out by an ambient Milnor datum.**  An ambient global
algebra surjecting compatibly onto every chart, with the Milnor lifting
condition, needs no separate surjectivity hypothesis: the chart quotient maps
being morphisms for the three Hopf operations, its kernel is a Hopf ideal. -/
noncomputable def milnorAmbientHopfIdeal
    (D : AmbientMilnorData B Q rl rr I A)
    (hcounitAmb : AmbientCounitCompatibility I B D.chartMap)
    (hantipodeAmb : AmbientAntipodeCompatibility I B D.chartMap)
    (hcomulAmb : AmbientComulCompatibility I D.compatible) :
    HopfIdeal R A :=
  ambientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D.compatible hcounitAmb
    hantipodeAmb hcomulAmb D.ambientMap_surjective

/-- **The `n`-chart coordinate equalizer of an ambient Milnor datum is a
quotient of the ambient algebra by a Hopf ideal.** -/
noncomputable def milnorAmbientQuotientEquiv
    (D : AmbientMilnorData B Q rl rr I A)
    (hcounitAmb : AmbientCounitCompatibility I B D.chartMap)
    (hantipodeAmb : AmbientAntipodeCompatibility I B D.chartMap)
    (hcomulAmb : AmbientComulCompatibility I D.compatible) :
    (A ⧸ (milnorAmbientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft
      hantipodeRight counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D
      hcounitAmb hantipodeAmb hcomulAmb).toIdeal) ≃ₐ[R] 𝔈 :=
  ambientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D.compatible hcounitAmb
    hantipodeAmb hcomulAmb D.ambientMap_surjective

variable [Algebra.FiniteType R A]

/-- **The descended group of an ambient Milnor datum is a closed subgroup of
the ambient group.** -/
noncomputable def milnorDescendedClosedSubgroup
    (D : AmbientMilnorData B Q rl rr I A)
    (hcounitAmb : AmbientCounitCompatibility I B D.chartMap)
    (hantipodeAmb : AmbientAntipodeCompatibility I B D.chartMap)
    (hcomulAmb : AmbientComulCompatibility I D.compatible) :
    (ambientAffineGroup R A).ClosedSubgroup :=
  ⟨milnorAmbientHopfIdeal I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D hcounitAmb hantipodeAmb
    hcomulAmb⟩

/-- The coordinate algebra of that closed subgroup is the coordinate
equalizer. -/
noncomputable def milnorDescendedClosedSubgroupCoordEquiv
    (D : AmbientMilnorData B Q rl rr I A)
    (hcounitAmb : AmbientCounitCompatibility I B D.chartMap)
    (hantipodeAmb : AmbientAntipodeCompatibility I B D.chartMap)
    (hcomulAmb : AmbientComulCompatibility I D.compatible) :
    (milnorDescendedClosedSubgroup I B Q rl rr antipodeOverlap hantipodeLeft
      hantipodeRight counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D
      hcounitAmb hantipodeAmb hcomulAmb).toAffineGroup.Coord ≃ₐ[R] 𝔈 :=
  milnorAmbientQuotientEquiv I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
    counitOverlap hcounitLeft hcounitRight hbot hdist hΔ D hcounitAmb hantipodeAmb
    hcomulAmb

end MilnorDatum

end GlobalEmbedding

end ClosedEmbedding

end FamilyChartEqualizer

end VasiuICM
