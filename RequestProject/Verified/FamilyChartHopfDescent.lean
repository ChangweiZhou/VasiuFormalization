import RequestProject.Verified.FamilyChartEqualizer
import RequestProject.Concrete.FamilyIdealQuotientEqualizer
import RequestProject.Conditional.AE3FamilyTensorEqualizerDescent

/-!
# The descended Hopf operations of the `n`-chart coordinate equalizer

Building on `RequestProject/Verified/FamilyChartEqualizer.lean`, this file
descends the three Hopf operations of the charts to the `n`-chart coordinate
equalizer `E`:

* `descendedCounit` — the chart counits `B i → R ⧸ I i` of a compatible family
  form a compatible family of chartwise classes, hence come from a unique
  element of the base ring.  Uniqueness uses only `⨅ i, I i = ⊥`; existence
  uses the distributivity law of `n`-fold patching, which
  `FamilyPatchingObstruction` shows cannot be dropped.
* `descendedAntipode` — the chart antipodes act coordinatewise; no hypothesis
  on the ideals is needed.
* `descendedComul` — the unique lift of the chart comultiplications through the
  chart tensor evaluations, via the cross-base tensor descent framework.  Its
  uniqueness half is the `n`-chart joint injectivity proved in
  `AE3FamilyTensorEqualizerDescent`, so over a finite exhaustive closed cover
  the only remaining input is that the comultiplication is in range.

Each descended operation is characterised by its chart evaluations, which is
what makes it *the* descent of the chart operations rather than an unrelated
structure on the same algebra.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

open FamilyIdealQuotientEqualizer

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

/-! ## The descended counit -/

section Counit

variable (counit : ∀ i, B i →ₐ[R] R ⧸ I i)
variable (counitOverlap : ∀ i j, Q i j → R ⧸ (I i ⊔ I j))
variable (hcounitLeft : ∀ (i j : ι) (b : B i),
  counitOverlap i j (rl i j b) = toOverlapLeft I i j (counit i b))
variable (hcounitRight : ∀ (i j : ι) (b : B j),
  counitOverlap i j (rr i j b) = toOverlapRight I i j (counit j b))

/-- The chartwise counit values of a compatible coordinate family. -/
def counitFamily (x : Equalizer B Q rl rr) : ∀ i, R ⧸ I i := fun i => counit i (x.1 i)

include hcounitLeft hcounitRight in
/-- The chartwise counit values of a compatible family agree on every pairwise
overlap. -/
theorem counitFamily_compatible (x : Equalizer B Q rl rr) :
    counitFamily I B Q rl rr counit x ∈ Compatible I := by
  intro i j
  show toOverlapLeft I i j (counit i (x.1 i)) = toOverlapRight I i j (counit j (x.1 j))
  rw [← hcounitLeft i j (x.1 i), ← hcounitRight i j (x.1 j), compatible x i j]

/-- The chartwise counit values, as a ring homomorphism into the compatible
families of chartwise classes. -/
def counitFamilyHom : Equalizer B Q rl rr →+* Compatible I where
  toFun x := ⟨counitFamily I B Q rl rr counit x,
    counitFamily_compatible I B Q rl rr counit counitOverlap hcounitLeft hcounitRight x⟩
  map_one' := Subtype.ext (funext fun i => (counit i).map_one)
  map_mul' _ _ := Subtype.ext (funext fun i => (counit i).map_mul _ _)
  map_zero' := Subtype.ext (funext fun i => (counit i).map_zero)
  map_add' _ _ := Subtype.ext (funext fun i => (counit i).map_add _ _)

variable [Fintype ι]
variable (hbot : (⨅ i, I i) = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))

/-- **The descended counit.**  Over a finite exhaustive closed cover satisfying
the distributivity law, the chartwise counits of a compatible coordinate family
are the chart classes of a unique element of the base ring. -/
noncomputable def descendedCounit : Equalizer B Q rl rr →ₐ[R] R where
  toRingHom := ((baseEquivCompatible I hbot hdist).symm.toRingHom).comp
    (counitFamilyHom I B Q rl rr counit counitOverlap hcounitLeft hcounitRight)
  commutes' r := by
    have hfam : counitFamilyHom I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
        (algebraMap R (Equalizer B Q rl rr) r) = fromBase I r := by
      apply Subtype.ext
      funext i
      show counit i ((algebraMap R (Equalizer B Q rl rr) r).1 i) = Ideal.Quotient.mk (I i) r
      have h : (algebraMap R (Equalizer B Q rl rr) r).1 i = algebraMap R (B i) r := rfl
      rw [h, AlgHom.commutes]
      rfl
    show (baseEquivCompatible I hbot hdist).symm
      (counitFamilyHom I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
        (algebraMap R (Equalizer B Q rl rr) r)) = r
    rw [hfam]
    exact (baseEquivCompatible I hbot hdist).symm_apply_apply r

/-- The descended counit is characterised by its chart evaluations: on every
chart it is the chart counit. -/
@[simp]
theorem mk_descendedCounit (x : Equalizer B Q rl rr) (i : ι) :
    Ideal.Quotient.mk (I i)
        (descendedCounit I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
          hbot hdist x) =
      counit i (x.1 i) := by
  have h := (baseEquivCompatible I hbot hdist).apply_symm_apply
    (counitFamilyHom I B Q rl rr counit counitOverlap hcounitLeft hcounitRight x)
  exact congrArg (fun y : Compatible I => y.1 i) h

/-- The descended counit is the *only* map to the base ring inducing the chart
counits; this uses only the exhaustiveness of the cover. -/
theorem descendedCounit_unique (x : Equalizer B Q rl rr) (r : R)
    (hr : ∀ i, Ideal.Quotient.mk (I i) r = counit i (x.1 i)) :
    r = descendedCounit I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
      hbot hdist x := by
  have hsub : r - descendedCounit I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
      hbot hdist x ∈ ⨅ i, I i := by
    refine Submodule.mem_iInf _ |>.2 fun i => ?_
    have hzero : Ideal.Quotient.mk (I i)
        (r - descendedCounit I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
          hbot hdist x) = 0 := by
      rw [map_sub, hr i, mk_descendedCounit, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  rw [hbot] at hsub
  have hzero : r - descendedCounit I B Q rl rr counit counitOverlap hcounitLeft hcounitRight
      hbot hdist x = 0 := hsub
  exact sub_eq_zero.mp hzero

end Counit

/-! ## The descended antipode -/

section Antipode

variable [∀ i, Algebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (antipode : ∀ i, B i →ₗ[R ⧸ I i] B i)
variable (antipodeOverlap : ∀ i j, Q i j → Q i j)
variable (hantipodeLeft : ∀ (i j : ι) (b : B i),
  rl i j (antipode i b) = antipodeOverlap i j (rl i j b))
variable (hantipodeRight : ∀ (i j : ι) (b : B j),
  rr i j (antipode j b) = antipodeOverlap i j (rr i j b))

/-- Chart evaluation is semilinear along the chart quotient of bases. -/
theorem evaluate_smul (r : R) (x : Equalizer B Q rl rr) (i : ι) :
    (r • x).1 i = Ideal.Quotient.mk (I i) r • x.1 i := by
  have h : (r • x).1 i = r • x.1 i := rfl
  rw [h, Algebra.smul_def, IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i) r,
    ← Algebra.smul_def]
  rfl

omit [∀ (i : ι), IsScalarTower R (R ⧸ I i) (B i)] in
include hantipodeLeft hantipodeRight in
/-- The chartwise antipode values of a compatible family are again
compatible. -/
theorem antipodeFamily_compatible (x : Equalizer B Q rl rr) :
    (fun i => antipode i (x.1 i)) ∈ Equalizer B Q rl rr := by
  intro i j
  rw [hantipodeLeft i j (x.1 i), hantipodeRight i j (x.1 j), compatible x i j]

/-- **The descended antipode**, acting coordinatewise.  No hypothesis on the
chart ideals is needed. -/
def descendedAntipode : Equalizer B Q rl rr →ₗ[R] Equalizer B Q rl rr where
  toFun x := ⟨fun i => antipode i (x.1 i),
    antipodeFamily_compatible I B Q rl rr antipode antipodeOverlap
      hantipodeLeft hantipodeRight x⟩
  map_add' _ _ := Subtype.ext (funext fun i => (antipode i).map_add _ _)
  map_smul' r x := by
    refine Subtype.ext (funext fun i => ?_)
    show antipode i ((r • x).1 i) = (r • ⟨fun i => antipode i (x.1 i), _⟩ :
      Equalizer B Q rl rr).1 i
    rw [evaluate_smul I B Q rl rr r x i, (antipode i).map_smul]
    show Ideal.Quotient.mk (I i) r • antipode i (x.1 i) = _
    rw [evaluate_smul I B Q rl rr r
      ⟨fun i => antipode i (x.1 i),
        antipodeFamily_compatible I B Q rl rr antipode antipodeOverlap
          hantipodeLeft hantipodeRight x⟩ i]

@[simp]
theorem evaluate_descendedAntipode (x : Equalizer B Q rl rr) (i : ι) :
    (descendedAntipode I B Q rl rr antipode antipodeOverlap
      hantipodeLeft hantipodeRight x).1 i = antipode i (x.1 i) :=
  rfl

end Antipode

/-! ## The descended comultiplication -/

section Comul

variable [∀ i, Algebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (localComul : ∀ i, B i →ₐ[R ⧸ I i] B i ⊗[R ⧸ I i] B i)

/-- The chart evaluation of the equalizer, read as a homomorphism over the
chart base map `R → R ⧸ I i`. -/
def chartScalarEvaluation (i : ι) :
    ScalarExtensionAlgHom R (R ⧸ I i) (Equalizer B Q rl rr) (B i)
      (Ideal.Quotient.mk (I i)) where
  toRingHom := (evaluate B Q rl rr i).toRingHom
  commutes' r := by
    show (algebraMap R (Equalizer B Q rl rr) r).1 i = algebraMap (R ⧸ I i) (B i)
      (Ideal.Quotient.mk (I i) r)
    have h : (algebraMap R (Equalizer B Q rl rr) r).1 i = algebraMap R (B i) r := rfl
    rw [h, IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i) r]
    rfl

@[simp]
theorem chartScalarEvaluation_apply (i : ι) (x : Equalizer B Q rl rr) :
    chartScalarEvaluation I B Q rl rr i x = x.1 i :=
  rfl

/-- Unique tensor effectivity for the `n`-chart coordinate equalizer, with the
native chart tensor squares `B i ⊗[R ⧸ I i] B i` as targets. -/
abbrev ComulEffectivity : Prop :=
  CrossBaseTensorDescent.Effectivity (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul

/-- Existence half of tensor effectivity. -/
abbrev ComulInRange : Prop :=
  CrossBaseTensorDescent.ComultiplicationInRange (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul

/-- **Effectivity from flatness.**  Over a finite exhaustive closed cover, the
uniqueness half of tensor descent is automatic for a flat coordinate algebra:
only the range condition remains. -/
theorem comulEffectivity_of_inRange_of_flat [Fintype ι]
    (hbot : (⨅ i, I i) = ⊥)
    [Module.Flat R (Equalizer B Q rl rr)]
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] ((Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr)) →+
        B i ⊗[R ⧸ I i] B i)
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : (Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr)),
      CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
          (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) i z =
        comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (hrange : ComulInRange I B Q rl rr localComul) :
    ComulEffectivity I B Q rl rr localComul :=
  CrossBaseTensorDescent.effectivity_of_inRange_of_family_flat
    (fun i => R ⧸ I i) B (Equalizer B Q rl rr) (fun i => Ideal.Quotient.mk (I i))
    (chartScalarEvaluation I B Q rl rr) localComul I hbot id comparison hinjective
    hfactor hrange

/-- **The descended comultiplication** of the `n`-chart coordinate
equalizer. -/
noncomputable def descendedComul (h : ComulEffectivity I B Q rl rr localComul) :
    Equalizer B Q rl rr →ₐ[R] (Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr) :=
  CrossBaseTensorDescent.liftAlgHom (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul h

/-- The descended comultiplication is characterised by its chart evaluations:
on every chart it is the chart comultiplication. -/
@[simp]
theorem tensorEvaluation_descendedComul (h : ComulEffectivity I B Q rl rr localComul)
    (x : Equalizer B Q rl rr) (i : ι) :
    CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
        (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) i
        (descendedComul I B Q rl rr localComul h x) =
      localComul i (x.1 i) :=
  CrossBaseTensorDescent.evaluation_liftAlgHom (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul h x i

/-- Uniqueness of the descended comultiplication at each point. -/
theorem descendedComul_unique (h : ComulEffectivity I B Q rl rr localComul)
    (x : Equalizer B Q rl rr)
    (z : (Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr))
    (hz : ∀ i : ι,
      CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
          (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) i z =
        localComul i (x.1 i)) :
    z = descendedComul I B Q rl rr localComul h x :=
  CrossBaseTensorDescent.liftFun_unique (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul h x z hz

end Comul

end FamilyChartEqualizer

end VasiuICM
