import RequestProject.Verified.FamilyChartCoassoc

/-!
# The descended Hopf algebra of an `n`-chart coordinate equalizer

`FamilyChartHopfDescent` constructs the three descended operations of the
`n`-chart coordinate equalizer `E`, `FamilyChartHopfLaws` proves the counit and
antipode identities, and `FamilyChartCoassoc` proves coassociativity.  This
file packages all of that into genuine `Bialgebra R E` and `HopfAlgebra R E`
instances.

The only remaining inputs are the ones already used to build the operations:
the overlap compatibilities of the chart counits and chart antipodes, an
exhaustive finite closed cover `⨅ i, I i = ⊥` with the distributivity needed
to glue global scalars, tensor effectivity for the chart comultiplications,
flatness of `E`, and bijectivity of the chart coordinate comparisons
`(R ⧸ I i) ⊗[R] E → B i` (Milnor patching).
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

open FamilyIdealQuotientEqualizer

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

section Assembly

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
variable [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)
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

local notation "𝔈" => Equalizer B Q rl rr

/-- Abbreviation for the descended counit in this section. -/
local notation "ε" =>
  hopfCounit I B Q rl rr counitOverlap hcounitLeft hcounitRight hbot hdist

/-- Abbreviation for the descended comultiplication in this section. -/
local notation "Δ" => hopfComul I B Q rl rr hΔ

omit [∀ i, HopfAlgebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
  [Fintype ι] in
/-- `Algebra.TensorProduct.map f id` agrees with the linear `rTensor`. -/
private theorem algMap_rTensor_apply {C : Type*} [CommRing C] [Algebra R C]
    (f : 𝔈 →ₐ[R] C) (z : 𝔈 ⊗[R] 𝔈) :
    Algebra.TensorProduct.map f (AlgHom.id R (Equalizer B Q rl rr)) z =
      f.toLinearMap.rTensor (Equalizer B Q rl rr) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

omit [∀ i, HopfAlgebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
  [Fintype ι] in
/-- `Algebra.TensorProduct.map id f` agrees with the linear `lTensor`. -/
private theorem algMap_lTensor_apply {C : Type*} [CommRing C] [Algebra R C]
    (f : 𝔈 →ₐ[R] C) (z : 𝔈 ⊗[R] 𝔈) :
    Algebra.TensorProduct.map (AlgHom.id R (Equalizer B Q rl rr)) f z =
      f.toLinearMap.lTensor (Equalizer B Q rl rr) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The algebra-homomorphism form of the left counit identity, as required by
`Bialgebra.ofAlgHom`. -/
theorem hopfComul_counit_left_algHom :
    (Algebra.TensorProduct.map ε (AlgHom.id R (Equalizer B Q rl rr))).comp Δ =
      (Algebra.TensorProduct.lid R (Equalizer B Q rl rr)).symm.toAlgHom := by
  refine AlgHom.ext fun a => ?_
  change Algebra.TensorProduct.map ε (AlgHom.id R (Equalizer B Q rl rr)) (Δ a) = _
  rw [algMap_rTensor_apply, hopfComul_rTensor_counit]
  rfl

/-- The algebra-homomorphism form of the right counit identity. -/
theorem hopfComul_counit_right_algHom :
    (Algebra.TensorProduct.map (AlgHom.id R (Equalizer B Q rl rr)) ε).comp Δ =
      (Algebra.TensorProduct.rid R R (Equalizer B Q rl rr)).symm.toAlgHom := by
  refine AlgHom.ext fun a => ?_
  change Algebra.TensorProduct.map (AlgHom.id R (Equalizer B Q rl rr)) ε (Δ a) = _
  rw [algMap_lTensor_apply, hopfComul_lTensor_counit]
  rfl

omit [∀ i, HopfAlgebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
  [Fintype ι] in
/-- The two associators of the triple tensor power agree. -/
private theorem algAssoc_apply_eq (w : (𝔈 ⊗[R] 𝔈) ⊗[R] 𝔈) :
    Algebra.TensorProduct.assoc R R R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
        (Equalizer B Q rl rr) w =
      TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
        (Equalizer B Q rl rr) w := by
  have key :
      (Algebra.TensorProduct.assoc R R R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
          (Equalizer B Q rl rr)).toLinearMap =
        (TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
          (Equalizer B Q rl rr)).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    rfl
  simpa only [AlgEquiv.toLinearMap_apply, LinearEquiv.coe_coe] using!
    LinearMap.congr_fun key w

include hbot in
/-- The algebra-homomorphism form of coassociativity, as required by
`Bialgebra.ofAlgHom`. -/
theorem hopfComul_coassoc_algHom
    [Module.Flat R (Equalizer B Q rl rr)]
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) :
    (Algebra.TensorProduct.assoc R R R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
          (Equalizer B Q rl rr)).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id R (Equalizer B Q rl rr))).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id R (Equalizer B Q rl rr)) Δ).comp Δ := by
  refine AlgHom.ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  -- Mathlib v4.31: `rw` no longer matches these local lemmas; state the target directly.
  have h := hopfComul_coassoc_of_coordinate_flat I B Q rl rr hΔ hbot hbij a
  convert h using 2
  all_goals first
    | rfl
    | exact algMap_rTensor_apply _ _
    | exact algMap_lTensor_apply _ _
    | exact algAssoc_apply_eq _
    | (congr 1; exact algMap_rTensor_apply _ _)
    | (rw [algAssoc_apply_eq]; congr 1; exact algMap_rTensor_apply _ _)

/-- **The descended bialgebra** of the `n`-chart coordinate equalizer. -/
noncomputable def familyBialgebra
    [Module.Flat R (Equalizer B Q rl rr)]
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) :
    Bialgebra R (Equalizer B Q rl rr) :=
  Bialgebra.ofAlgHom Δ ε
    (hopfComul_coassoc_algHom (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
      (hbot := hbot) (hΔ := hΔ) hbij)
    (hopfComul_counit_left_algHom (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
      (counitOverlap := counitOverlap) (hcounitLeft := hcounitLeft)
      (hcounitRight := hcounitRight) (hbot := hbot) (hdist := hdist) (hΔ := hΔ))
    (hopfComul_counit_right_algHom (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
      (counitOverlap := counitOverlap) (hcounitLeft := hcounitLeft)
      (hcounitRight := hcounitRight) (hbot := hbot) (hdist := hdist) (hΔ := hΔ))

/-- **The descended Hopf algebra** of the `n`-chart coordinate equalizer: the
comultiplication, counit and antipode are all descended from the charts, and
every Hopf identity is proved rather than assumed. -/
noncomputable def familyHopfAlgebra
    [Module.Flat R (Equalizer B Q rl rr)]
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) :
    HopfAlgebra R (Equalizer B Q rl rr) := by
  letI : Bialgebra R (Equalizer B Q rl rr) :=
    familyBialgebra (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
      (counitOverlap := counitOverlap) (hcounitLeft := hcounitLeft)
      (hcounitRight := hcounitRight) (hbot := hbot) (hdist := hdist) (hΔ := hΔ) hbij
  exact
    { antipode :=
        hopfAntipode I B Q rl rr antipodeOverlap hantipodeLeft hantipodeRight
      mul_antipode_rTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact mul_hopfAntipode_rTensor_hopfComul (I := I) (B := B) (Q := Q) (rl := rl)
          (rr := rr) (antipodeOverlap := antipodeOverlap)
          (hantipodeLeft := hantipodeLeft) (hantipodeRight := hantipodeRight)
          (counitOverlap := counitOverlap) (hcounitLeft := hcounitLeft)
          (hcounitRight := hcounitRight) (hbot := hbot) (hdist := hdist) (hΔ := hΔ) a
      mul_antipode_lTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact mul_hopfAntipode_lTensor_hopfComul (I := I) (B := B) (Q := Q) (rl := rl)
          (rr := rr) (antipodeOverlap := antipodeOverlap)
          (hantipodeLeft := hantipodeLeft) (hantipodeRight := hantipodeRight)
          (counitOverlap := counitOverlap) (hcounitLeft := hcounitLeft)
          (hcounitRight := hcounitRight) (hbot := hbot) (hdist := hdist) (hΔ := hΔ) a }

/-- **The descended Hopf algebra under Milnor patching.**  The bijectivity of
the chart comparisons is replaced by its geometric source: each chart
evaluation is surjective with kernel exactly `I i • E`. -/
noncomputable def familyHopfAlgebraOfMilnor
    [Module.Flat R (Equalizer B Q rl rr)]
    (hsurj : ∀ i, Function.Surjective (evaluate B Q rl rr i))
    (hker : ∀ i, LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I i • (⊤ : Submodule R (Equalizer B Q rl rr))) :
    HopfAlgebra R (Equalizer B Q rl rr) :=
  familyHopfAlgebra (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
    (antipodeOverlap := antipodeOverlap) (hantipodeLeft := hantipodeLeft)
    (hantipodeRight := hantipodeRight) (counitOverlap := counitOverlap)
    (hcounitLeft := hcounitLeft) (hcounitRight := hcounitRight)
    (hbot := hbot) (hdist := hdist) (hΔ := hΔ)
    (fun i => chartComparison_bijective I B Q rl rr i (hsurj i) (hker i))

/-- **The descended Hopf algebra from range plus Milnor patching.**  Tensor
effectivity is no longer an input: only the existence half (the chart
comultiplications are realised by some global tensor) is needed, uniqueness
being supplied by flatness and Milnor patching. -/
noncomputable def familyHopfAlgebraOfMilnorRange
    [Module.Flat R (Equalizer B Q rl rr)]
    (hrange : ComulInRange I B Q rl rr (chartComul I B))
    (hsurj : ∀ i, Function.Surjective (evaluate B Q rl rr i))
    (hker : ∀ i, LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I i • (⊤ : Submodule R (Equalizer B Q rl rr))) :
    HopfAlgebra R (Equalizer B Q rl rr) :=
  familyHopfAlgebraOfMilnor (I := I) (B := B) (Q := Q) (rl := rl) (rr := rr)
    (antipodeOverlap := antipodeOverlap) (hantipodeLeft := hantipodeLeft)
    (hantipodeRight := hantipodeRight) (counitOverlap := counitOverlap)
    (hcounitLeft := hcounitLeft) (hcounitRight := hcounitRight)
    (hbot := hbot) (hdist := hdist)
    (hΔ := comulEffectivity_of_inRange_of_milnor I B Q rl rr hbot
      (fun i => chartComparison_bijective I B Q rl rr i (hsurj i) (hker i)) hrange)
    hsurj hker

end Assembly

end FamilyChartEqualizer

end VasiuICM
