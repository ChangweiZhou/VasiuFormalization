import RequestProject.Verified.BaseChangeAmbientMilnor
import RequestProject.Verified.HopfStructureTransport
import RequestProject.Verified.FamilyChartClosedEmbedding
import RequestProject.Verified.FamilyChartAmbientComul

/-!
# The Hopf side of the base-change chart diagram

`BaseChangeAmbientMilnor` constructs the ambient Milnor datum of the chart
diagram that every flat `R`-algebra `A` carries tautologically, namely its own
base changes `B i = A ⧸ I i · A` along a family of chart ideals.  What that
file leaves as *input* is the Hopf side: chart Hopf structures on the base
changes and the three ambient compatibilities of the closed embedding.

This file supplies them.  If `A` is a Hopf algebra over `R`, then each chart
`A ⧸ I i · A` is canonically the base change `(R ⧸ I i) ⊗[R] A`
(`chartTensorEquiv`), so it inherits a Hopf structure over its own base
`R ⧸ I i` by `VasiuICM.HopfTransport.transportHopfAlgebra`, and the three
operations are computed on chart classes by the ambient ones.
-/

open TensorProduct

namespace VasiuICM

namespace BaseChangeChartDiagram

open FamilyAlgebraPatching FamilyChartEqualizer

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} {A : Type w} [CommRing A]
variable (I : ι → Ideal R)

section Base

variable [Algebra R A]

/-! ## The chart base -/

/-- Each base-change chart is an algebra over its own chart base `R ⧸ I i`. -/
noncomputable def chartAlgebra (i : ι) : Algebra (R ⧸ I i) (Chart A I i) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (fun _ hr => Ideal.mem_comap.2 (Ideal.mem_map_of_mem _ hr))

attribute [local instance] chartAlgebra

@[simp]
theorem algebraMap_chart_mk (i : ι) (r : R) :
    algebraMap (R ⧸ I i) (Chart A I i) (Ideal.Quotient.mk (I i) r)
      = Ideal.Quotient.mk (chartIdeal A I i) (algebraMap R A r) := rfl

/-- The chart base map is compatible with the global base. -/
noncomputable def chartTower (i : ι) : IsScalarTower R (R ⧸ I i) (Chart A I i) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] chartTower

/-! ## The chart is the base change -/

/-- The base-change chart `A ⧸ I i · A` is the base change `(R ⧸ I i) ⊗[R] A`,
as a ring. -/
noncomputable def chartRingEquiv (i : ι) :
    Chart A I i ≃+* ((R ⧸ I i) ⊗[R] A) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (I i)).toRingEquiv.trans
    (Algebra.TensorProduct.comm R A (R ⧸ I i)).toRingEquiv

theorem chartRingEquiv_mk (i : ι) (a : A) :
    chartRingEquiv I i (Ideal.Quotient.mk (chartIdeal A I i) a)
      = (1 : R ⧸ I i) ⊗ₜ[R] a := by
  show (Algebra.TensorProduct.comm R A (R ⧸ I i))
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (I i))
        (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (I i)) a)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  simp

/-- **The base-change chart is the base change**, as an algebra over the chart
base `R ⧸ I i`. -/
noncomputable def chartTensorEquiv (i : ι) :
    Chart A I i ≃ₐ[R ⧸ I i] ((R ⧸ I i) ⊗[R] A) :=
  AlgEquiv.ofRingEquiv (f := chartRingEquiv I i) (by
    intro s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [algebraMap_chart_mk, chartRingEquiv_mk,
      show algebraMap (R ⧸ I i) ((R ⧸ I i) ⊗[R] A) (Ideal.Quotient.mk (I i) r)
        = (Ideal.Quotient.mk (I i) r) ⊗ₜ[R] (1 : A) from rfl,
      Algebra.algebraMap_eq_smul_one r, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def]
    simp)

@[simp]
theorem chartTensorEquiv_mk (i : ι) (a : A) :
    chartTensorEquiv I i (Ideal.Quotient.mk (chartIdeal A I i) a)
      = (1 : R ⧸ I i) ⊗ₜ[R] a :=
  chartRingEquiv_mk I i a

theorem chartTensorEquiv_symm_one_tmul (i : ι) (a : A) :
    (chartTensorEquiv I i).symm ((1 : R ⧸ I i) ⊗ₜ[R] a)
      = Ideal.Quotient.mk (chartIdeal A I i) a := by
  rw [← chartTensorEquiv_mk I i a, AlgEquiv.symm_apply_apply]

end Base

/-! ## The chart Hopf structure -/

section Hopf

variable [HopfAlgebra R A]

attribute [local instance] chartAlgebra chartTower

/-- **The base-change chart of a Hopf algebra is a Hopf algebra over the chart
base**, transported from the base change `(R ⧸ I i) ⊗[R] A`. -/
noncomputable def chartHopfAlgebra (i : ι) : HopfAlgebra (R ⧸ I i) (Chart A I i) := by
  exact HopfTransport.transportHopfAlgebra (D := (R ⧸ I i) ⊗[R] A) (chartTensorEquiv I i)

attribute [local instance] chartHopfAlgebra

/-- The chart counit is the reduction of the ambient counit. -/
theorem chart_counit_mk (i : ι) (a : A) :
    Coalgebra.counit (R := R ⧸ I i) (Ideal.Quotient.mk (chartIdeal A I i) a)
      = Ideal.Quotient.mk (I i) (Coalgebra.counit (R := R) a) := by
  rw [HopfTransport.counit_transportHopfAlgebra, HopfTransport.transportCounit_apply,
    chartTensorEquiv_mk, TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

/-- The chart antipode is the reduction of the ambient antipode. -/
theorem chart_antipode_mk (i : ι) (a : A) :
    HopfAlgebra.antipode (R ⧸ I i) (Ideal.Quotient.mk (chartIdeal A I i) a)
      = Ideal.Quotient.mk (chartIdeal A I i) (HopfAlgebra.antipode R a) := by
  rw [HopfTransport.antipode_transportHopfAlgebra, HopfTransport.transportAntipode_apply,
    chartTensorEquiv_mk, TensorProduct.antipode_def,
    show (TensorProduct.AlgebraTensorModule.map (HopfAlgebra.antipode (R ⧸ I i))
        (HopfAlgebra.antipode R)) ((1 : R ⧸ I i) ⊗ₜ[R] a)
        = (HopfAlgebra.antipode (R ⧸ I i) (1 : R ⧸ I i)) ⊗ₜ[R]
          (HopfAlgebra.antipode R a) from rfl,
    HopfAlgebra.antipode_one, chartTensorEquiv_symm_one_tmul]

/-! ## The overlap operations -/

/-- The ambient antipode preserves a chart submodule. -/
theorem antipode_mem_smul_top {J : Ideal R} {x : A} (hx : x ∈ J • (⊤ : Submodule R A)) :
    HopfAlgebra.antipode R x ∈ J • (⊤ : Submodule R A) := by
  have h : J • (⊤ : Submodule R A) ≤
      Submodule.comap (HopfAlgebra.antipode R) (J • (⊤ : Submodule R A)) :=
    Submodule.smul_le.2 fun r hr n _ => by
      have hmap : HopfAlgebra.antipode R (r • n) = r • HopfAlgebra.antipode R n :=
        map_smul _ _ _
      rw [Submodule.mem_comap, hmap]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
  exact h hx

/-- The overlap ideal of two base-change charts is the chart ideal of the sum. -/
theorem chartIdeal_sup (i j : ι) :
    chartIdeal A I i ⊔ chartIdeal A I j = Ideal.map (algebraMap R A) (I i ⊔ I j) :=
  (Ideal.map_sup _ _ _).symm

/-- Membership in the overlap ideal, read on `R`-submodules. -/
theorem mem_chartIdeal_sup_iff (i j : ι) (x : A) :
    x ∈ chartIdeal A I i ⊔ chartIdeal A I j ↔ x ∈ (I i ⊔ I j) • (⊤ : Submodule R A) := by
  rw [chartIdeal_sup]
  constructor
  · intro hx
    have hx' : x ∈ Submodule.restrictScalars R (Ideal.map (algebraMap R A) (I i ⊔ I j)) := hx
    rwa [← Ideal.smul_top_eq_map] at hx'
  · intro hx
    rw [Ideal.smul_top_eq_map (S := A)] at hx
    exact hx

/-- The ambient antipode descends to the overlap of two base-change charts. -/
noncomputable def overlapAntipode (i j : ι) : Overlap A I i j → Overlap A I i j := fun q =>
  Quotient.liftOn' q
    (fun a => Ideal.Quotient.mk (chartIdeal A I i ⊔ chartIdeal A I j)
      (HopfAlgebra.antipode R a))
    (fun a b hab => by
      have hmem : a - b ∈ chartIdeal A I i ⊔ chartIdeal A I j :=
        Ideal.Quotient.eq.mp (Quotient.sound hab)
      refine Ideal.Quotient.eq.mpr ?_
      rw [← map_sub]
      exact (mem_chartIdeal_sup_iff I i j _).mpr
        (antipode_mem_smul_top ((mem_chartIdeal_sup_iff I i j _).mp hmem)))

@[simp]
theorem overlapAntipode_mk (i j : ι) (a : A) :
    overlapAntipode I i j (Ideal.Quotient.mk (chartIdeal A I i ⊔ chartIdeal A I j) a)
      = Ideal.Quotient.mk (chartIdeal A I i ⊔ chartIdeal A I j) (HopfAlgebra.antipode R a) :=
  rfl

/-- The ambient counit descends to the overlap of two base-change charts. -/
noncomputable def overlapCounit (i j : ι) : Overlap A I i j → R ⧸ (I i ⊔ I j) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk (I i ⊔ I j)).comp (Bialgebra.counitAlgHom R A).toRingHom)
    (by
      intro x hx
      have h : Ideal.map (algebraMap R A) (I i ⊔ I j) ≤
          RingHom.ker ((Ideal.Quotient.mk (I i ⊔ I j)).comp
            (Bialgebra.counitAlgHom R A).toRingHom) := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.counitAlgHom_apply,
          Bialgebra.counit_algebraMap]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
      have hx' : x ∈ Ideal.map (algebraMap R A) (I i ⊔ I j) := by
        rw [← chartIdeal_sup I i j]
        exact hx
      exact h hx')

@[simp]
theorem overlapCounit_mk (i j : ι) (a : A) :
    overlapCounit I i j (Ideal.Quotient.mk (chartIdeal A I i ⊔ chartIdeal A I j) a)
      = Ideal.Quotient.mk (I i ⊔ I j) (Coalgebra.counit (R := R) a) :=
  rfl

/-! ## The overlap compatibilities -/

theorem overlapAntipode_left (i j : ι) (b : Chart A I i) :
    restrLeft I i j (chartAntipode I (Chart A I) i b)
      = overlapAntipode I i j (restrLeft I i j b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  show restrLeft I i j (HopfAlgebra.antipode (R ⧸ I i) _) = _
  rw [chart_antipode_mk]
  rfl

theorem overlapAntipode_right (i j : ι) (b : Chart A I j) :
    restrRight I i j (chartAntipode I (Chart A I) j b)
      = overlapAntipode I i j (restrRight I i j b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  show restrRight I i j (HopfAlgebra.antipode (R ⧸ I j) _) = _
  rw [chart_antipode_mk]
  rfl

theorem overlapCounit_left (i j : ι) (b : Chart A I i) :
    overlapCounit I i j (restrLeft I i j b)
      = FamilyIdealQuotientEqualizer.toOverlapLeft I i j (chartCounit I (Chart A I) i b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  show overlapCounit I i j (Ideal.Quotient.mk _ a)
    = FamilyIdealQuotientEqualizer.toOverlapLeft I i j
        (Coalgebra.counit (R := R ⧸ I i) (Ideal.Quotient.mk (chartIdeal A I i) a))
  rw [overlapCounit_mk, chart_counit_mk]
  rfl

theorem overlapCounit_right (i j : ι) (b : Chart A I j) :
    overlapCounit I i j (restrRight I i j b)
      = FamilyIdealQuotientEqualizer.toOverlapRight I i j (chartCounit I (Chart A I) j b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  show overlapCounit I i j (Ideal.Quotient.mk _ a)
    = FamilyIdealQuotientEqualizer.toOverlapRight I i j
        (Coalgebra.counit (R := R ⧸ I j) (Ideal.Quotient.mk (chartIdeal A I j) a))
  rw [overlapCounit_mk, chart_counit_mk]
  rfl

/-! ## The ambient compatibilities -/

/-- **The chart quotient maps match the chart counits with the ambient
counit.** -/
theorem ambientCounitCompatibility :
    AmbientCounitCompatibility (A := A) I (Chart A I) (chartMap I) :=
  fun i a => chart_counit_mk I i a

/-- **The chart quotient maps intertwine the antipodes.** -/
theorem ambientAntipodeCompatibility :
    AmbientAntipodeCompatibility (A := A) I (Chart A I) (chartMap I) :=
  fun i a => chart_antipode_mk I i a

/-- **The chart quotient maps intertwine the comultiplications.** -/
theorem ambientComulCompatibility :
    AmbientComulCompatibility I (ambientCompatibility I (A := A)) := by
  intro i a
  have key : ∀ z : A ⊗[R] A,
      TensorProduct.map (chartTensorEquiv I i).symm.toLinearMap
          (chartTensorEquiv I i).symm.toLinearMap
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R (R ⧸ I i) R (R ⧸ I i)
            (R ⧸ I i) (R ⧸ I i) A A ((1 : (R ⧸ I i) ⊗[R ⧸ I i] (R ⧸ I i)) ⊗ₜ[R] z))
        = CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) (Chart A I)
            (Equalizer (Chart A I) (Overlap A I) (restrLeft I) (restrRight I))
            (fun i => Ideal.Quotient.mk (I i))
            (chartScalarEvaluation I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)) i
            (TensorProduct.map (ambientMap (ambientCompatibility I)).toLinearMap
              (ambientMap (ambientCompatibility I)).toLinearMap z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        rw [tensorEvaluation_map_ambientMap, Algebra.TensorProduct.one_def,
          show (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R (R ⧸ I i) R (R ⧸ I i)
              (R ⧸ I i) (R ⧸ I i) A A)
                (((1 : R ⧸ I i) ⊗ₜ[R ⧸ I i] (1 : R ⧸ I i)) ⊗ₜ[R] (x ⊗ₜ[R] y))
              = ((1 : R ⧸ I i) ⊗ₜ[R] x) ⊗ₜ[R ⧸ I i] ((1 : R ⧸ I i) ⊗ₜ[R] y) from rfl,
          TensorProduct.map_tmul]
        show (chartTensorEquiv I i).symm ((1 : R ⧸ I i) ⊗ₜ[R] x) ⊗ₜ[R ⧸ I i]
            (chartTensorEquiv I i).symm ((1 : R ⧸ I i) ⊗ₜ[R] y) = _
        rw [chartTensorEquiv_symm_one_tmul, chartTensorEquiv_symm_one_tmul]
        rfl
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add, map_add]
  show Coalgebra.comul (R := R ⧸ I i) (Ideal.Quotient.mk (chartIdeal A I i) a) = _
  rw [HopfTransport.comul_transportHopfAlgebra, HopfTransport.transportComul_apply,
    chartTensorEquiv_mk, TensorProduct.comul_tmul, Bialgebra.comul_one]
  exact key (Coalgebra.comul (R := R) a)

end Hopf

/-! ## The descended Hopf structure of the base-change diagram -/

section Descent

variable [HopfAlgebra R A]
variable [Fintype ι] [DecidableEq ι] [Module.Flat R A]
variable (hbot : ⨅ i, I i = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))

attribute [local instance] chartAlgebra chartTower chartHopfAlgebra

include hbot hdist in
/-- The coordinate equalizer of the base-change diagram is flat, being
isomorphic to `A`. -/
theorem equalizerFlat :
    Module.Flat R (Equalizer (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)) :=
  Module.Flat.of_linearEquiv (baseChangeEqualizerEquiv I hbot hdist).symm.toLinearEquiv

include hdist in
/-- The chart comultiplications of the base-change diagram are realised by the
ambient comultiplication. -/
theorem baseChangeComulInRange :
    ComulInRange I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
      (chartComul I (Chart A I)) := by
  refine comulInRange_of_ambientComul I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (baseChangeAmbientMilnorData I hdist) (Bialgebra.comulAlgHom R A) (fun i a => ?_)
  have halg : ∀ z : A ⊗[R] A,
      Algebra.TensorProduct.map (baseChangeAmbientMilnorData I hdist).ambientMap
          (baseChangeAmbientMilnorData I hdist).ambientMap z
        = TensorProduct.map (ambientMap (ambientCompatibility I (A := A))).toLinearMap
            (ambientMap (ambientCompatibility I (A := A))).toLinearMap z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  rw [halg]
  exact (ambientComulCompatibility I i a).symm

include hbot hdist in
/-- Tensor effectivity for the base-change diagram: the descended
comultiplication exists and is unique. -/
theorem baseChangeComulEffectivity :
    ComulEffectivity I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
      (chartComul I (Chart A I)) := by
  haveI := equalizerFlat (A := A) I hbot hdist
  exact comulEffectivity_of_inRange_of_milnor I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    hbot
    (fun i => chartComparison_bijective I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I) i
      ((baseChangeAmbientMilnorData I hdist).evaluate_surjective i)
      ((baseChangeAmbientMilnorData I hdist).ker_evaluate i))
    (baseChangeComulInRange I hdist)

include hbot hdist in
/-- **The Hopf ideal cut out by the base-change chart diagram of a flat Hopf
algebra.**  Every input of the `n`-chart closed-embedding theorem is now
discharged: the chart Hopf structures, the overlap compatibilities of the chart
counits and antipodes, the three ambient compatibilities, tensor effectivity
and surjectivity of the ambient coordinate map. -/
noncomputable def baseChangeAmbientHopfIdeal : HopfIdeal R A :=
  milnorAmbientHopfIdeal I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (overlapAntipode I) (overlapAntipode_left I) (overlapAntipode_right I)
    (overlapCounit I) (overlapCounit_left I) (overlapCounit_right I) hbot hdist
    (baseChangeComulEffectivity I hbot hdist) (baseChangeAmbientMilnorData I hdist)
    (ambientCounitCompatibility I) (ambientAntipodeCompatibility I)
    (ambientComulCompatibility I)

include hbot hdist in
/-- **The base-change closed embedding is an isomorphism**: over an exhaustive
closed cover satisfying the distributivity law, a flat Hopf algebra is cut out
of itself by the zero Hopf ideal, i.e. it *is* the coordinate equalizer of its
own base changes. -/
theorem baseChangeAmbientHopfIdeal_eq_bot :
    (baseChangeAmbientHopfIdeal (A := A) I hbot hdist).toIdeal = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have hker : (ambientMap (ambientCompatibility I (A := A))) x = 0 := hx
  have hinj := baseChangeAmbientMap_injective (A := A) I hbot hdist
  have : x = 0 := hinj (by rw [show (baseChangeAmbientMilnorData I hdist).ambientMap x
    = (ambientMap (ambientCompatibility I (A := A))) x from rfl, hker, map_zero])
  simpa using! this

/-! ### The Hopf structure of `A` is the descended one -/

/-- The descended counit of the base-change equalizer is the ambient counit. -/
theorem hopfCounit_baseChangeEqualizerEquiv (a : A) :
    hopfCounit I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I) (overlapCounit I)
        (overlapCounit_left I) (overlapCounit_right I) hbot hdist
        (baseChangeEqualizerEquiv I hbot hdist a) = Coalgebra.counit (R := R) a :=
  hopfCounit_ambientMap I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (overlapCounit I) (overlapCounit_left I) (overlapCounit_right I) hbot hdist
    (ambientCompatibility I) (ambientCounitCompatibility I) a

/-- The descended antipode of the base-change equalizer is the ambient
antipode. -/
theorem hopfAntipode_baseChangeEqualizerEquiv (a : A) :
    hopfAntipode I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I) (overlapAntipode I)
        (overlapAntipode_left I) (overlapAntipode_right I)
        (baseChangeEqualizerEquiv I hbot hdist a)
      = baseChangeEqualizerEquiv I hbot hdist (HopfAlgebra.antipode R a) :=
  hopfAntipode_ambientMap I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (overlapAntipode I) (overlapAntipode_left I) (overlapAntipode_right I)
    (ambientCompatibility I) (ambientAntipodeCompatibility I) a

/-- The descended comultiplication of the base-change equalizer is the ambient
comultiplication. -/
theorem hopfComul_baseChangeEqualizerEquiv (a : A) :
    hopfComul I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
        (baseChangeComulEffectivity I hbot hdist) (baseChangeEqualizerEquiv I hbot hdist a)
      = TensorProduct.map (baseChangeEqualizerEquiv I hbot hdist).toLinearMap
          (baseChangeEqualizerEquiv I hbot hdist).toLinearMap (Coalgebra.comul (R := R) a) :=
  hopfComul_ambientMap I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (baseChangeComulEffectivity I hbot hdist) (ambientCompatibility I)
    (ambientComulCompatibility I) a

end Descent

/-! ## The descended closed subgroup -/

section Group

variable [HopfAlgebra R A] [Fintype ι] [DecidableEq ι] [Module.Flat R A] [Algebra.FiniteType R A]
variable (hbot : ⨅ i, I i = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))

attribute [local instance] chartAlgebra chartTower chartHopfAlgebra

include hbot hdist in
/-- The affine group descended from the base-change chart diagram, as a closed
subgroup of the ambient group `Spec A`. -/
noncomputable def baseChangeDescendedClosedSubgroup :
    (ambientAffineGroup R A).ClosedSubgroup :=
  milnorDescendedClosedSubgroup I (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
    (overlapAntipode I) (overlapAntipode_left I) (overlapAntipode_right I)
    (overlapCounit I) (overlapCounit_left I) (overlapCounit_right I) hbot hdist
    (baseChangeComulEffectivity I hbot hdist) (baseChangeAmbientMilnorData I hdist)
    (ambientCounitCompatibility I) (ambientAntipodeCompatibility I)
    (ambientComulCompatibility I)

include hbot hdist in
/-- **The group descended from the base-change chart diagram of a flat Hopf
algebra is the whole ambient group.**  Glueing a finite-type flat affine group
from its own base changes along an exhaustive closed cover recovers the group
itself, not a proper closed subgroup. -/
theorem baseChangeDescendedClosedSubgroup_eq_whole :
    baseChangeDescendedClosedSubgroup (A := A) I hbot hdist
      = AffineGroupHopf.ClosedSubgroup.whole (ambientAffineGroup R A) := by
  refine AffineGroupHopf.ClosedSubgroup.ext (HopfIdeal.ext ?_)
  simpa using! baseChangeAmbientHopfIdeal_eq_bot I hbot hdist

include hbot hdist in
/-- The coordinate algebra of the descended closed subgroup is the ambient
algebra itself. -/
noncomputable def baseChangeDescendedCoordEquiv :
    (baseChangeDescendedClosedSubgroup (A := A) I hbot hdist).toAffineGroup.Coord ≃ₐ[R] A :=
  (milnorDescendedClosedSubgroupCoordEquiv I (Chart A I) (Overlap A I) (restrLeft I)
    (restrRight I) (overlapAntipode I) (overlapAntipode_left I) (overlapAntipode_right I)
    (overlapCounit I) (overlapCounit_left I) (overlapCounit_right I) hbot hdist
    (baseChangeComulEffectivity I hbot hdist) (baseChangeAmbientMilnorData I hdist)
    (ambientCounitCompatibility I) (ambientAntipodeCompatibility I)
    (ambientComulCompatibility I)).trans (baseChangeEqualizerEquiv I hbot hdist).symm

end Group

/-! ## The Dedekind case -/

section Dedekind

variable [HopfAlgebra R A] [Fintype ι] [DecidableEq ι] [Module.Flat R A] [IsDedekindDomain R]
variable (hbot : ⨅ i, I i = ⊥)

attribute [local instance] chartAlgebra chartTower chartHopfAlgebra

include hbot in
/-- Over a Dedekind base the distributivity hypothesis is automatic, so every
flat Hopf algebra carries the base-change ambient Hopf ideal for an arbitrary
finite family of chart ideals with trivial intersection. -/
noncomputable def dedekindBaseChangeAmbientHopfIdeal : HopfIdeal R A :=
  baseChangeAmbientHopfIdeal I hbot
    (FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain I)

include hbot in
/-- **Over a Dedekind base a flat Hopf algebra is the Hopf-algebra coordinate
equalizer of its own base changes**, along any finite family of chart ideals
with trivial intersection: the cut-out Hopf ideal is `⊥`. -/
theorem dedekindBaseChangeAmbientHopfIdeal_eq_bot :
    (dedekindBaseChangeAmbientHopfIdeal (A := A) I hbot).toIdeal = ⊥ :=
  baseChangeAmbientHopfIdeal_eq_bot I hbot
    (FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain I)

end Dedekind

end BaseChangeChartDiagram

end VasiuICM
