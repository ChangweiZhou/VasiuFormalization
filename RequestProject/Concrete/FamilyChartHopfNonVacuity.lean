import RequestProject.Verified.FamilyChartHopfAlgebra

/-!
# Non-vacuity of the `n`-chart Hopf descent hypotheses

`FamilyChartHopfAlgebra.familyHopfAlgebraOfMilnorRange` builds a Hopf algebra
on the `n`-chart coordinate equalizer out of a bundle of hypotheses: overlap
compatibilities for the chart counits and chart antipodes, an exhaustive finite
closed cover with the distributivity law, flatness of the equalizer, Milnor
patching for the chart evaluations, and the range half of tensor effectivity.

This file shows that the bundle is satisfiable, by verifying every one of its
hypotheses for the *tautological* diagram of a finite exhaustive closed cover:
the chart algebras are the quotients `R ⧸ I i` themselves, each carrying the
trivial Hopf structure over its own base, and the overlap algebras are the
`R ⧸ (I i ⊔ I j)`.  For that diagram the coordinate equalizer is `R`, and the
descended Hopf algebra is the trivial Hopf algebra of `R` over itself.

`intHopfAlgebra` records a completely concrete instance with no hypotheses
left, over `ℤ`.
-/

open TensorProduct

namespace VasiuICM

namespace TautologicalChartDiagram

open FamilyIdealQuotientEqualizer FamilyChartEqualizer

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)

/-! ## The tautological diagram -/

/-- Restriction from the `i`-th chart to the `(i, j)` overlap. -/
noncomputable def restrLeft (i j : ι) : (R ⧸ I i) →ₐ[R] R ⧸ (I i ⊔ I j) where
  toRingHom := toOverlapLeft I i j
  commutes' r := by
    show toOverlapLeft I i j (Ideal.Quotient.mk (I i) r) = _
    rw [toOverlapLeft_mk]
    rfl

/-- Restriction from the `j`-th chart to the `(i, j)` overlap. -/
noncomputable def restrRight (i j : ι) : (R ⧸ I j) →ₐ[R] R ⧸ (I i ⊔ I j) where
  toRingHom := toOverlapRight I i j
  commutes' r := by
    show toOverlapRight I i j (Ideal.Quotient.mk (I j) r) = _
    rw [toOverlapRight_mk]
    rfl

/-- The coordinate equalizer of the tautological diagram. -/
noncomputable abbrev tautEqualizer : Subalgebra R (∀ i, R ⧸ I i) :=
  Equalizer (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j)) (restrLeft I) (restrRight I)

@[simp]
theorem algebraMap_tautEqualizer_apply (r : R) (i : ι) :
    (algebraMap R (tautEqualizer I) r).1 i = Ideal.Quotient.mk (I i) r := rfl

/-! ## The equalizer is the base ring -/

theorem algebraMap_tautEqualizer_bijective [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Function.Bijective (algebraMap R (tautEqualizer I)) := by
  constructor
  · intro r r' hrr
    refine fromBase_injective I hbot ?_
    apply Subtype.ext
    funext i
    have := congrArg (fun x : tautEqualizer I => x.1 i) hrr
    simpa only [algebraMap_tautEqualizer_apply, fromBase_apply] using! this
  · intro x
    obtain ⟨r, hr⟩ := fromBase_surjective_of_distributive I hdist ⟨x.1, x.2⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    funext i
    have := congrArg (fun y : Compatible I => y.1 i) hr
    simpa only [fromBase_apply] using! this

/-- The coordinate equalizer of the tautological diagram is the base ring. -/
noncomputable def tautEquiv [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    R ≃ₐ[R] tautEqualizer I :=
  AlgEquiv.ofBijective (Algebra.ofId R (tautEqualizer I))
    (algebraMap_tautEqualizer_bijective I hbot hdist)

theorem tautEqualizer_flat [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Module.Flat R (tautEqualizer I) :=
  Module.Flat.of_linearEquiv (tautEquiv I hbot hdist).symm.toLinearEquiv

/-! ## Milnor patching for the tautological diagram -/

theorem evaluate_tautEqualizer_surjective (i : ι) :
    Function.Surjective
      (evaluate (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
        (restrLeft I) (restrRight I) i) := by
  intro b
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨algebraMap R (tautEqualizer I) r, rfl⟩

theorem ker_evaluate_tautEqualizer [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (i : ι) :
    LinearMap.ker
        (evaluate (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
          (restrLeft I) (restrRight I) i).toLinearMap =
      I i • (⊤ : Submodule R (tautEqualizer I)) := by
  apply le_antisymm
  · intro x hx
    have hx0 : x.1 i = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨r, rfl⟩ := (algebraMap_tautEqualizer_bijective I hbot hdist).2 x
    have hr : r ∈ I i := by
      have : Ideal.Quotient.mk (I i) r = 0 := hx0
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have : algebraMap R (tautEqualizer I) r = r • (1 : tautEqualizer I) := by
      rw [Algebra.smul_def, mul_one]
    rw [this]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [Submodule.smul_le]
    intro r hr x _
    refine LinearMap.mem_ker.mpr ?_
    show (r • x).1 i = 0
    have hval : (r • x).1 i = Ideal.Quotient.mk (I i) r * x.1 i := by
      show (r • x.1) i = _
      rw [Pi.smul_apply, Algebra.smul_def]
      rfl
    rw [hval, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]

/-! ## The Hopf data of the tautological diagram -/

theorem chartCounit_taut (i : ι) (b : R ⧸ I i) :
    chartCounit I (fun i => R ⧸ I i) i b = b := by
  show Coalgebra.counit (R := R ⧸ I i) b = b
  simp

theorem chartAntipode_taut (i : ι) (b : R ⧸ I i) :
    chartAntipode I (fun i => R ⧸ I i) i b = b := by
  show HopfAlgebra.antipode (R := R ⧸ I i) b = b
  simp

theorem chartComul_taut (i : ι) (b : R ⧸ I i) :
    chartComul I (fun i => R ⧸ I i) i b = (1 : R ⧸ I i) ⊗ₜ[R ⧸ I i] b := by
  show Coalgebra.comul (R := R ⧸ I i) b = _
  simp [Coalgebra.comul]

theorem taut_hcounitLeft (i j : ι) (b : R ⧸ I i) :
    (id : R ⧸ (I i ⊔ I j) → R ⧸ (I i ⊔ I j)) (restrLeft I i j b) =
      toOverlapLeft I i j (chartCounit I (fun i => R ⧸ I i) i b) := by
  rw [chartCounit_taut]
  rfl

theorem taut_hcounitRight (i j : ι) (b : R ⧸ I j) :
    (id : R ⧸ (I i ⊔ I j) → R ⧸ (I i ⊔ I j)) (restrRight I i j b) =
      toOverlapRight I i j (chartCounit I (fun i => R ⧸ I i) j b) := by
  rw [chartCounit_taut]
  rfl

theorem taut_hantipodeLeft (i j : ι) (b : R ⧸ I i) :
    restrLeft I i j (chartAntipode I (fun i => R ⧸ I i) i b) =
      (id : R ⧸ (I i ⊔ I j) → R ⧸ (I i ⊔ I j)) (restrLeft I i j b) := by
  rw [chartAntipode_taut]
  rfl

theorem taut_hantipodeRight (i j : ι) (b : R ⧸ I j) :
    restrRight I i j (chartAntipode I (fun i => R ⧸ I i) j b) =
      (id : R ⧸ (I i ⊔ I j) → R ⧸ (I i ⊔ I j)) (restrRight I i j b) := by
  rw [chartAntipode_taut]
  rfl

/-- The range half of tensor effectivity: the chart comultiplications are all
realised by the single global tensor `1 ⊗ a`. -/
theorem taut_comulInRange :
    ComulInRange I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
      (restrLeft I) (restrRight I) (chartComul I (fun i => R ⧸ I i)) := by
  intro a
  refine ⟨(1 : tautEqualizer I) ⊗ₜ[R] a, fun i => ?_⟩
  rw [CrossBaseTensorDescent.tensorEvaluation_tmul, chartComul_taut]
  rfl

/-! ## The descended Hopf algebra of the tautological diagram -/

/-- **Non-vacuity.**  Every hypothesis of the `n`-chart Hopf descent is
satisfied by the tautological diagram of a finite exhaustive closed cover
obeying the distributivity law, so the descent really produces a Hopf
algebra. -/
noncomputable def tautHopfAlgebra [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    HopfAlgebra R (tautEqualizer I) := by
  letI : Module.Flat R (tautEqualizer I) := tautEqualizer_flat I hbot hdist
  exact familyHopfAlgebraOfMilnorRange (I := I) (B := fun i => R ⧸ I i)
    (Q := fun i j => R ⧸ (I i ⊔ I j)) (rl := restrLeft I) (rr := restrRight I)
    (antipodeOverlap := fun _ _ => id)
    (hantipodeLeft := taut_hantipodeLeft I) (hantipodeRight := taut_hantipodeRight I)
    (counitOverlap := fun _ _ => id)
    (hcounitLeft := taut_hcounitLeft I) (hcounitRight := taut_hcounitRight I)
    (hbot := hbot) (hdist := hdist)
    (hrange := taut_comulInRange I)
    (evaluate_tautEqualizer_surjective I)
    (ker_evaluate_tautEqualizer I hbot hdist)

end TautologicalChartDiagram

/-! ## A completely concrete instance -/

namespace TautologicalChartDiagram

/-- The one-chart family of the zero ideal is an exhaustive closed cover. -/
theorem iInf_bot_fin_one : (⨅ _ : Fin 1, (⊥ : Ideal ℤ)) = ⊥ := by simp

/-- The distributivity law is automatic for a one-element index type. -/
theorem dist_fin_one (a : Fin 1) (s : Finset (Fin 1)) :
    (⨅ i ∈ s, (⊥ : Ideal ℤ)) ⊔ (⊥ : Ideal ℤ) =
      ⨅ i ∈ s, ((⊥ : Ideal ℤ) ⊔ (⊥ : Ideal ℤ)) :=
  FamilyIdealQuotientEqualizer.sup_iInf_eq_of_card_le_one (fun _ : Fin 1 => (⊥ : Ideal ℤ))
    a s (le_trans (Finset.card_le_univ s) (by simp))

/-- A Hopf algebra produced by the `n`-chart descent with no hypotheses left
open. -/
noncomputable def intHopfAlgebra :
    HopfAlgebra ℤ (tautEqualizer (fun _ : Fin 1 => (⊥ : Ideal ℤ))) :=
  tautHopfAlgebra (fun _ : Fin 1 => (⊥ : Ideal ℤ)) iInf_bot_fin_one dist_fin_one

end TautologicalChartDiagram

end VasiuICM
