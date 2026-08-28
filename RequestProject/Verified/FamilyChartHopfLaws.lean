import RequestProject.Verified.FamilyChartHopfDescent

/-!
# The Hopf identities of the descended `n`-chart operations

The charts of an `n`-chart quotient-indexed diagram carry Hopf algebra
structures over their own bases `R ⧸ I i`.  `FamilyChartHopfDescent` descends
the three operations to the coordinate equalizer `E`; this file proves that the
descended operations satisfy the Hopf identities, and assembles them into an
actual `Bialgebra R E` and `HopfAlgebra R E`.

All identities are checked chartwise: the chart evaluations of `E` are jointly
injective *by construction* (an element of `E` is literally a family), so the
counit and antipode identities need no hypothesis beyond the ones already used
to construct the operations.  Coassociativity is the one identity which is not
chartwise visible on `E` itself: it lives on the tensor cube, and is proved
from joint injectivity of the chart evaluations of the cube.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

open FamilyIdealQuotientEqualizer

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

section HopfLaws

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
variable [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

/-- The chart comultiplication, over the chart base. -/
noncomputable def chartComul (i : ι) := Bialgebra.comulAlgHom (R ⧸ I i) (B i)

/-- The chart counit, read over the global base. -/
noncomputable def chartCounit (i : ι) :=
  (Bialgebra.counitAlgHom (R ⧸ I i) (B i)).restrictScalars R

/-- The chart antipode, over the chart base. -/
noncomputable def chartAntipode (i : ι) :=
  HopfAlgebra.antipode (R := R ⧸ I i) (A := B i)

local notation "𝔈" => Equalizer B Q rl rr

local notation "TE" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr)

/-- Chart evaluation intertwines multiplication of a global tensor with
multiplication in the chart tensor square. -/
theorem evaluate_mul_tensor (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    (LinearMap.mul' R (Equalizer B Q rl rr) z).1 i =
      LinearMap.mul' (R ⧸ I i) (B i) (TE i z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      rfl
  | tmul a b =>
      rw [LinearMap.mul'_apply, CrossBaseTensorDescent.tensorEvaluation_tmul,
        LinearMap.mul'_apply]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add]
      show (LinearMap.mul' R (Equalizer B Q rl rr) x).1 i +
        (LinearMap.mul' R (Equalizer B Q rl rr) y).1 i = _
      rw [hx, hy, map_add]

section Antipode

variable (antipodeOverlap : ∀ i j, Q i j → Q i j)
variable (hantipodeLeft : ∀ (i j : ι) (b : B i),
  rl i j (chartAntipode I B i b) = antipodeOverlap i j (rl i j b))
variable (hantipodeRight : ∀ (i j : ι) (b : B j),
  rr i j (chartAntipode I B j b) = antipodeOverlap i j (rr i j b))

/-- The descended antipode of the `n`-chart coordinate equalizer. -/
noncomputable def hopfAntipode : 𝔈 →ₗ[R] 𝔈 :=
  descendedAntipode I B Q rl rr (chartAntipode I B) antipodeOverlap
    hantipodeLeft hantipodeRight

@[simp]
theorem evaluate_hopfAntipode (x : 𝔈) (i : ι) :
    (hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight x).1 i =
      chartAntipode I B i (x.1 i) :=
  rfl

/-- Chart evaluation of the antipode in the first tensor factor. -/
theorem tensorEvaluation_hopfAntipode_rTensor (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    TE i ((hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft
        hantipodeRight).rTensor (Equalizer B Q rl rr) z) =
      (chartAntipode I B i).rTensor (B i) (TE i z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      exact (TE i).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.rTensor_tmul]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Chart evaluation of the antipode in the second tensor factor. -/
theorem tensorEvaluation_hopfAntipode_lTensor (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    TE i ((hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft
        hantipodeRight).lTensor (Equalizer B Q rl rr) z) =
      (chartAntipode I B i).lTensor (B i) (TE i z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      exact (TE i).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.lTensor_tmul]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]

end Antipode

section Counit

variable (counitOverlap : ∀ i j, Q i j → R ⧸ (I i ⊔ I j))
variable (hcounitLeft : ∀ (i j : ι) (b : B i),
  counitOverlap i j (rl i j b) = toOverlapLeft I i j (chartCounit I B i b))
variable (hcounitRight : ∀ (i j : ι) (b : B j),
  counitOverlap i j (rr i j b) = toOverlapRight I i j (chartCounit I B j b))
variable [Fintype ι]
variable (hbot : (⨅ i, I i) = ⊥)
variable (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))

/-- The descended counit of the `n`-chart coordinate equalizer. -/
noncomputable def hopfCounit : 𝔈 →ₐ[R] R :=
  descendedCounit I B Q rl rr (chartCounit I B) counitOverlap hcounitLeft hcounitRight
    hbot hdist

@[simp]
theorem mk_hopfCounit (x : 𝔈) (i : ι) :
    Ideal.Quotient.mk (I i)
        (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist x) =
      chartCounit I B i (x.1 i) :=
  mk_descendedCounit I B Q rl rr (chartCounit I B) counitOverlap hcounitLeft hcounitRight
    hbot hdist x i

/-- Chart evaluation commutes with contracting the descended counit in the
first tensor factor. -/
theorem evaluate_lid_rTensor_hopfCounit (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    (TensorProduct.lid R (Equalizer B Q rl rr)
        ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
          hdist).toLinearMap.rTensor (Equalizer B Q rl rr) z)).1 i =
      TensorProduct.lid (R ⧸ I i) (B i)
        ((Bialgebra.counitAlgHom (R ⧸ I i) (B i)).toLinearMap.rTensor (B i) (TE i z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero, map_zero]
      rw [show ((0 : Equalizer B Q rl rr)).1 i = 0 from rfl, map_zero, map_zero]
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, evaluate_smul I B Q rl rr]
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, mk_hopfCounit]
      rfl
  | add x y hx hy =>
      have hcoe : ∀ u v : Equalizer B Q rl rr, (u + v).1 i = u.1 i + v.1 i := fun _ _ => rfl
      simp only [map_add, hcoe, hx, hy]

/-- Chart evaluation commutes with contracting the descended counit in the
second tensor factor. -/
theorem evaluate_rid_lTensor_hopfCounit (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    (TensorProduct.rid R (Equalizer B Q rl rr)
        ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
          hdist).toLinearMap.lTensor (Equalizer B Q rl rr) z)).1 i =
      TensorProduct.rid (R ⧸ I i) (B i)
        ((Bialgebra.counitAlgHom (R ⧸ I i) (B i)).toLinearMap.lTensor (B i) (TE i z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero, map_zero]
      rw [show ((0 : Equalizer B Q rl rr)).1 i = 0 from rfl, map_zero, map_zero]
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, evaluate_smul I B Q rl rr]
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, mk_hopfCounit]
      rfl
  | add x y hx hy =>
      have hcoe : ∀ u v : Equalizer B Q rl rr, (u + v).1 i = u.1 i + v.1 i := fun _ _ => rfl
      simp only [map_add, hcoe, hx, hy]

end Counit

section HopfIdentities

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

/-- The descended comultiplication of the `n`-chart coordinate equalizer. -/
noncomputable def hopfComul : 𝔈 →ₐ[R] 𝔈 ⊗[R] 𝔈 :=
  descendedComul I B Q rl rr (chartComul I B) hΔ

omit [Fintype ι] in
@[simp]
theorem tensorEvaluation_hopfComul (x : 𝔈) (i : ι) :
    TE i (hopfComul I B Q rl rr hΔ x) = chartComul I B i (x.1 i) :=
  tensorEvaluation_descendedComul I B Q rl rr (chartComul I B) hΔ x i

/-- **The left counit identity** for the descended operations. -/
theorem hopfComul_rTensor_counit (a : 𝔈) :
    (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.rTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a) =
      (1 : R) ⊗ₜ[R] a := by
  have key : TensorProduct.lid R (Equalizer B Q rl rr)
      ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.rTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a)) = a := by
    refine ext_of_forall_evaluate B Q rl rr fun i => ?_
    show (TensorProduct.lid R (Equalizer B Q rl rr) _).1 i = a.1 i
    rw [evaluate_lid_rTensor_hopfCounit, tensorEvaluation_hopfComul]
    have hchart := Coalgebra.rTensor_counit_comul (R := R ⧸ I i) (a.1 i)
    show TensorProduct.lid (R ⧸ I i) (B i)
      ((LinearMap.rTensor (B i) (Coalgebra.counit (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) = a.1 i
    rw [hchart, TensorProduct.lid_tmul, one_smul]
  calc
    (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.rTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a)
        = (TensorProduct.lid R (Equalizer B Q rl rr)).symm
            (TensorProduct.lid R (Equalizer B Q rl rr)
              ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
                hdist).toLinearMap.rTensor (Equalizer B Q rl rr)
                (hopfComul I B Q rl rr hΔ a))) :=
          ((TensorProduct.lid R (Equalizer B Q rl rr)).symm_apply_apply _).symm
    _ = (TensorProduct.lid R (Equalizer B Q rl rr)).symm a := by rw [key]
    _ = (1 : R) ⊗ₜ[R] a := rfl

/-- **The right counit identity** for the descended operations. -/
theorem hopfComul_lTensor_counit (a : 𝔈) :
    (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.lTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a) =
      a ⊗ₜ[R] (1 : R) := by
  have key : TensorProduct.rid R (Equalizer B Q rl rr)
      ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.lTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a)) = a := by
    refine ext_of_forall_evaluate B Q rl rr fun i => ?_
    show (TensorProduct.rid R (Equalizer B Q rl rr) _).1 i = a.1 i
    rw [evaluate_rid_lTensor_hopfCounit, tensorEvaluation_hopfComul]
    have hchart := Coalgebra.lTensor_counit_comul (R := R ⧸ I i) (a.1 i)
    show TensorProduct.rid (R ⧸ I i) (B i)
      ((LinearMap.lTensor (B i) (Coalgebra.counit (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) = a.1 i
    rw [hchart, TensorProduct.rid_tmul, one_smul]
  calc
    (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
        hdist).toLinearMap.lTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a)
        = (TensorProduct.rid R (Equalizer B Q rl rr)).symm
            (TensorProduct.rid R (Equalizer B Q rl rr)
              ((hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot
                hdist).toLinearMap.lTensor (Equalizer B Q rl rr)
                (hopfComul I B Q rl rr hΔ a))) :=
          ((TensorProduct.rid R (Equalizer B Q rl rr)).symm_apply_apply _).symm
    _ = (TensorProduct.rid R (Equalizer B Q rl rr)).symm a := by rw [key]
    _ = a ⊗ₜ[R] (1 : R) := rfl

/-- **The right antipode identity** for the descended operations. -/
theorem mul_hopfAntipode_rTensor_hopfComul (a : 𝔈) :
    LinearMap.mul' R (Equalizer B Q rl rr)
        ((hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft
          hantipodeRight).rTensor (Equalizer B Q rl rr)
          (hopfComul I B Q rl rr hΔ a)) =
      algebraMap R (Equalizer B Q rl rr)
        (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a) := by
  refine ext_of_forall_evaluate B Q rl rr fun i => ?_
  show (LinearMap.mul' R (Equalizer B Q rl rr) _).1 i = _
  rw [evaluate_mul_tensor I B Q rl rr,
    tensorEvaluation_hopfAntipode_rTensor I B Q rl rr antipodeOverlap hantipodeLeft
      hantipodeRight,
    tensorEvaluation_hopfComul I B Q rl rr hΔ]
  have hchart := LinearMap.congr_fun
    (HopfAlgebra.mul_antipode_rTensor_comul (R := R ⧸ I i) (A := B i)) (a.1 i)
  show LinearMap.mul' (R ⧸ I i) (B i)
      ((LinearMap.rTensor (B i) (HopfAlgebra.antipode (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) = _
  rw [show LinearMap.mul' (R ⧸ I i) (B i)
      ((LinearMap.rTensor (B i) (HopfAlgebra.antipode (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) =
      algebraMap (R ⧸ I i) (B i) (Coalgebra.counit (R := R ⧸ I i) (a.1 i)) from hchart]
  show algebraMap (R ⧸ I i) (B i) (chartCounit I B i (a.1 i)) =
    algebraMap R (B i)
      (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a)
  rw [← mk_hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a i,
    ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i)]

/-- **The left antipode identity** for the descended operations. -/
theorem mul_hopfAntipode_lTensor_hopfComul (a : 𝔈) :
    LinearMap.mul' R (Equalizer B Q rl rr)
        ((hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft
          hantipodeRight).lTensor (Equalizer B Q rl rr)
          (hopfComul I B Q rl rr hΔ a)) =
      algebraMap R (Equalizer B Q rl rr)
        (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a) := by
  refine ext_of_forall_evaluate B Q rl rr fun i => ?_
  show (LinearMap.mul' R (Equalizer B Q rl rr) _).1 i = _
  rw [evaluate_mul_tensor I B Q rl rr,
    tensorEvaluation_hopfAntipode_lTensor I B Q rl rr antipodeOverlap hantipodeLeft
      hantipodeRight,
    tensorEvaluation_hopfComul I B Q rl rr hΔ]
  have hchart := LinearMap.congr_fun
    (HopfAlgebra.mul_antipode_lTensor_comul (R := R ⧸ I i) (A := B i)) (a.1 i)
  show LinearMap.mul' (R ⧸ I i) (B i)
      ((LinearMap.lTensor (B i) (HopfAlgebra.antipode (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) = _
  rw [show LinearMap.mul' (R ⧸ I i) (B i)
      ((LinearMap.lTensor (B i) (HopfAlgebra.antipode (R := R ⧸ I i)))
        (Coalgebra.comul (R := R ⧸ I i) (a.1 i))) =
      algebraMap (R ⧸ I i) (B i) (Coalgebra.counit (R := R ⧸ I i) (a.1 i)) from hchart]
  show algebraMap (R ⧸ I i) (B i) (chartCounit I B i (a.1 i)) =
    algebraMap R (B i)
      (hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a)
  rw [← mk_hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist a i,
    ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i)]

end HopfIdentities

end HopfLaws

end FamilyChartEqualizer

end VasiuICM
