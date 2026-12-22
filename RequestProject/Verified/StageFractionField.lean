import RequestProject.Verified.StageModuleFinite
import Mathlib

/-!
# Lifting the adjacent quotient action to fraction fields, and the
adjacent fixed-field theorem (new-prompt §5–§6)

For a finite group `Q` acting on a domain `B` by `A`-algebra automorphisms
(`A ⊆ B` a faithful subalgebra of domains), the action lifts to the fraction
field `Frac(B)` fixing `Frac(A)` pointwise, and — when `A = B^Q` — the fixed
field of `Frac(B)` is exactly `Frac(A)`.

Generic layer:

* `VasiuICM.Verified.fracAction` — `Q →* (Frac B ≃ₐ[Frac A] Frac B)`, the
  fraction-field lift of `MulSemiringAction.toAlgAut`.
* `VasiuICM.Verified.fracAction_algebraMap` — compatibility of `fracAction` with
  the integral action: it extends the action on `B`.
* `VasiuICM.Verified.isInvariant_fractionRing` — if `Algebra.IsInvariant A B Q`
  (i.e. `A = B^Q`) with `Q` finite, then `Frac(B)^Q = Frac(A)` (the norm /
  denominator argument).

Tower specialization (`TwoGroupTower`):

* `adjacentFractionAction` (new-prompt §5) — `Q_i →* (Frac A_{i+1} ≃ₐ[Frac A_i]
  Frac A_{i+1})`, induced from `adjacentHom`.
* `adjacentFractionAction_algebraMap` — compatibility with the stage action.
* `adjacent_fraction_isInvariant` (new-prompt §6) — the adjacent fixed-field
  theorem `Frac(A_{i+1})^{Q_i} = Frac(A_i)`.
-/

namespace VasiuICM.Verified

section Generic

variable (A B Q : Type*) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Group Q] [MulSemiringAction Q B]
  [SMulCommClass Q A B]

/-- **Fraction-field lift of the algebra action** (new-prompt §5, generic).

The action of `Q` on `B` by `A`-algebra automorphisms (`MulSemiringAction.toAlgAut`)
lifts to `A`-fraction-field automorphisms `Frac B ≃ₐ[Frac A] Frac B`, via Mathlib's
`IsFractionRing.fieldEquivOfAlgEquivHom`.  The base algebra structure
`Frac A → Frac B` is the induced `FractionRing.liftAlgebra`. -/
noncomputable def fracAction :
    letI := FractionRing.liftAlgebra A (FractionRing B)
    Q →* (FractionRing B ≃ₐ[FractionRing A] FractionRing B) :=
  letI := FractionRing.liftAlgebra A (FractionRing B)
  haveI : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  (IsFractionRing.fieldEquivOfAlgEquivHom (A := A) (B := B)
    (FractionRing A) (FractionRing B)).comp (MulSemiringAction.toAlgAut Q A B)

/-- **`fracAction` extends the integral action** (new-prompt §5, generic).

`fracAction` applied to the image of `b ∈ B` in `Frac B` is the image of
`q • b`. -/
theorem fracAction_algebraMap (q : Q) (b : B) :
    letI := FractionRing.liftAlgebra A (FractionRing B)
    fracAction A B Q q (algebraMap B (FractionRing B) b)
      = algebraMap B (FractionRing B) (q • b) := by
  letI := FractionRing.liftAlgebra A (FractionRing B)
  haveI : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  show IsFractionRing.fieldEquivOfAlgEquiv (FractionRing A) (FractionRing B) (FractionRing B)
      (MulSemiringAction.toAlgAut Q A B q) (algebraMap B (FractionRing B) b) = _
  rw [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
  rfl

/-- The `Q`-action on `Frac B` obtained from `fracAction`; `q • y = fracAction q y`. -/
noncomputable def fracMulSemiringAction :
    letI := FractionRing.liftAlgebra A (FractionRing B)
    MulSemiringAction Q (FractionRing B) :=
  letI := FractionRing.liftAlgebra A (FractionRing B)
  MulSemiringAction.compHom _ (fracAction A B Q)

/-- **The product `∏_q q • s` is `Q`-invariant** (norm of a denominator).

For a finite group `Q` acting on the commutative ring `B` and any `s : B`, the
full orbit product `∏_{q} q • s` is fixed by every `p ∈ Q` (reindex the product
by left multiplication). -/
theorem prod_smul_invariant {C : Type*} [CommRing C] [Fintype Q] [MulSemiringAction Q C]
    (s : C) (p : Q) : p • (∏ q : Q, q • s) = ∏ q : Q, q • s := by
  rw [Finset.smul_prod']
  refine Fintype.prod_equiv (Equiv.mulLeft p) _ _ (fun q => ?_)
  rw [← mul_smul]
  rfl

/-- **Clearing denominators against the orbit norm.**

For `b s : B` with `s ≠ 0`, multiplying `b / s` (in `Frac B`) by the orbit norm
`∏_q q • s` lands in the image of `B`: the factor `1 • s = s` cancels the
denominator, leaving `b · ∏_{q ≠ 1} q • s`. -/
theorem exists_num_mul_prod_denom [Fintype Q] (b s : B) (hs : s ≠ 0) :
    ∃ c : B, algebraMap B (FractionRing B) b / algebraMap B (FractionRing B) s
        * algebraMap B (FractionRing B) (∏ q : Q, q • s) = algebraMap B (FractionRing B) c := by
  classical
  refine ⟨b * ∏ q ∈ Finset.univ.erase (1 : Q), q • s, ?_⟩
  have hN : (∏ q : Q, q • s) = s * ∏ q ∈ Finset.univ.erase (1 : Q), q • s := by
    rw [← Finset.mul_prod_erase Finset.univ (fun q => q • s) (Finset.mem_univ 1), one_smul]
  rw [hN]
  have hs' : algebraMap B (FractionRing B) s ≠ 0 := by
    simpa [IsFractionRing.to_map_eq_zero_iff] using! hs
  field_simp
  simp only [map_mul]
  ring

/-- The `Q`-action on `Frac B` extends the action on `B`: `q • (algebraMap b) =
algebraMap (q • b)`. -/
theorem frac_smul_algebraMap (q : Q) (b : B) :
    letI := FractionRing.liftAlgebra A (FractionRing B)
    letI := fracMulSemiringAction A B Q
    q • (algebraMap B (FractionRing B) b) = algebraMap B (FractionRing B) (q • b) := by
  letI := FractionRing.liftAlgebra A (FractionRing B)
  letI := fracMulSemiringAction A B Q
  exact fracAction_algebraMap A B Q q b

/-- **Invariance transfers to the numerator.**  If `y` and `N` are `Q`-invariant
and `y * algebraMap N = algebraMap c`, then `c` is `Q`-invariant. -/
theorem invariant_num_of_invariant (y : FractionRing B) (N c : B)
    (hy : letI := fracMulSemiringAction A B Q; ∀ q : Q, q • y = y)
    (hN : ∀ q : Q, q • N = N)
    (hc : y * algebraMap B (FractionRing B) N = algebraMap B (FractionRing B) c) :
    ∀ q : Q, q • c = c := by
  letI := FractionRing.liftAlgebra A (FractionRing B)
  letI := fracMulSemiringAction A B Q
  intro q
  have hkey : q • (algebraMap B (FractionRing B) c) = algebraMap B (FractionRing B) c := by
    rw [← hc, smul_mul', hy q, frac_smul_algebraMap, hN q]
  rw [frac_smul_algebraMap] at hkey
  exact IsFractionRing.injective B (FractionRing B) hkey

/-- **The adjacent fixed-field theorem, generic form** (new-prompt §6).

If `A = B^Q` (`Algebra.IsInvariant A B Q`) for a finite group `Q` acting on the
domain `B` by `A`-automorphisms, then the fixed field of `Q` acting on `Frac B`
is exactly `Frac A`, i.e. `Algebra.IsInvariant (Frac A) (Frac B) Q`.

Proof (denominator/norm argument).  For `y ∈ Frac B` fixed by `Q`, write
`y = b / s` with `s` a nonzero-divisor.  The norm `N = ∏_{q} q • s ∈ B` is
`Q`-invariant, hence lies in `A` (as `A = B^Q`), and `N ≠ 0`.  Then
`y · N = b · ∏_{q ≠ 1} (q • s)` is the image of an element `c ∈ B`; and `y · N`
is `Q`-invariant (both `y` and `N` are), so `c` is `Q`-invariant, hence `c ∈ A`.
Therefore `y = algebraMap (Frac A) (Frac B) (c / N)` lies in `Frac A`. -/
theorem isInvariant_fractionRing [Finite Q] [Algebra.IsInvariant A B Q] :
    letI := FractionRing.liftAlgebra A (FractionRing B)
    letI := fracMulSemiringAction A B Q
    Algebra.IsInvariant (FractionRing A) (FractionRing B) Q := by
  letI := FractionRing.liftAlgebra A (FractionRing B)
  letI := fracMulSemiringAction A B Q
  haveI := Fintype.ofFinite Q
  refine ⟨fun y hy => ?_⟩
  -- Step 1: write `y = b / s` with `s ≠ 0`.
  obtain ⟨b, s, hs0, hbs⟩ := IsFractionRing.div_surjective (A := B) y
  have hs : s ≠ 0 := nonZeroDivisors.ne_zero hs0
  -- Step 2: the orbit norm `N = ∏ q • s`.
  set N : B := ∏ q : Q, q • s with hNdef
  have hNinv : ∀ p : Q, p • N = N := prod_smul_invariant Q (C := B) s
  have hNne : N ≠ 0 := by
    rw [hNdef, Finset.prod_ne_zero_iff]
    intro q _ hq
    apply hs
    have h0 : q⁻¹ • (q • s) = q⁻¹ • (0 : B) := by rw [hq]
    rwa [inv_smul_smul, smul_zero] at h0
  obtain ⟨a, haN⟩ :=
    Algebra.IsInvariant.isInvariant (A := A) (B := B) (G := Q) N hNinv
  -- Step 3: clear denominators.
  obtain ⟨c, hc0⟩ := exists_num_mul_prod_denom B Q b s hs
  rw [hbs] at hc0
  -- Step 4: `c` is invariant.
  have hcinv : ∀ q : Q, q • c = c :=
    invariant_num_of_invariant A B Q y N c hy hNinv hc0
  obtain ⟨a', ha'c⟩ :=
    Algebra.IsInvariant.isInvariant (A := A) (B := B) (G := Q) c hcinv
  -- Step 5: assemble the witness.
  have hNne' : algebraMap B (FractionRing B) N ≠ 0 := by
    simpa [IsFractionRing.to_map_eq_zero_iff] using! hNne
  refine ⟨algebraMap A (FractionRing A) a' / algebraMap A (FractionRing A) a, ?_⟩
  rw [map_div₀,
    ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) a',
    ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) a,
    IsScalarTower.algebraMap_apply A B (FractionRing B) a',
    IsScalarTower.algebraMap_apply A B (FractionRing B) a,
    ha'c, haN, ← hc0, mul_div_cancel_right₀ _ hNne']

/-- **Normality of an invariant ring** (new-prompt §4, generic form).

If `B` is an integrally closed domain and `Q` is a finite group acting on `B` by
`A`-algebra automorphisms with `A = B^Q` (`Algebra.IsInvariant A B Q`), then `A`
is integrally closed.

Proof (direct fixed-subring argument).  For `x ∈ Frac A` integral over `A`, its
image `f x ∈ Frac B` (`f = algebraMap (Frac A) (Frac B)`) is integral over `A`,
hence over `B`; as `B` is integrally closed, `f x = algebraMap B (Frac B) b` for
some `b ∈ B`.  Since `f x` is fixed by `Q` (the automorphisms fix `Frac A`
pointwise), `b` is `Q`-invariant, so `b = algebraMap A B a` for some `a ∈ A`
(`A = B^Q`).  Then `f (algebraMap A (Frac A) a) = f x`, and `f` is injective, so
`x = algebraMap A (Frac A) a`. -/
theorem isIntegrallyClosed_of_isInvariant [Finite Q] [Algebra.IsInvariant A B Q]
    [IsIntegrallyClosed B] : IsIntegrallyClosed A := by
  letI := FractionRing.liftAlgebra A (FractionRing B)
  letI := fracMulSemiringAction A B Q
  haveI : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  haveI : FaithfulSMul A (FractionRing B) := inferInstance
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  set f := algebraMap (FractionRing A) (FractionRing B) with hf
  -- `f x` is integral over `A`, hence over `B`.
  have h1 : IsIntegral A (f x) :=
    hx.map (IsScalarTower.toAlgHom A (FractionRing A) (FractionRing B))
  have h2 : IsIntegral B (f x) := h1.tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  -- `f x` is `Q`-fixed, hence so is `b`.
  have hfix : ∀ q : Q, q • (f x) = f x := fun q => (fracAction A B Q q).commutes x
  have hbfix : ∀ q : Q, q • b = b := by
    intro q
    apply IsFractionRing.injective B (FractionRing B)
    rw [← frac_smul_algebraMap A B Q, hb]
    exact hfix q
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (B := B) (G := Q) b hbfix
  refine ⟨a, ?_⟩
  apply FaithfulSMul.algebraMap_injective (FractionRing A) (FractionRing B)
  rw [← hf, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) a,
    IsScalarTower.algebraMap_apply A B (FractionRing B) a, ha, hb]

end Generic

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B] [IsDomain B]

omit [IsDomain B] in
/-- `A_i → A_{i+1}` is faithful (the inclusion is injective). -/
theorem adjacent_faithfulSMul (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    FaithfulSMul (StageRing T i) (StageRing T (i+1)) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  rw [faithfulSMul_iff_algebraMap_injective]
  exact fun a b h => Subtype.ext (congrArg (Subtype.val : StageRing T (i+1) → B) h)

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
/-- **The adjacent fraction-field action** `Q_i →* (Frac A_{i+1} ≃ₐ[Frac A_i]
Frac A_{i+1})` (new-prompt §5).

Induced from `adjacentQuotientAlgAction` by lifting to fraction fields.  The base
algebra `Frac A_i → Frac A_{i+1}` is induced from `adjacentHom`. -/
noncomputable def adjacentFractionAction (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
    letI := FractionRing.liftAlgebra (StageRing T i) (FractionRing (StageRing T (i+1)))
    AdjacentQuotient T i hi →*
      (FractionRing (StageRing T (i+1)) ≃ₐ[FractionRing (StageRing T i)]
        FractionRing (StageRing T (i+1))) :=
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
  haveI : Algebra (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  haveI : FaithfulSMul (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  fracAction (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
/-- **Compatibility of the adjacent fraction action with the integral-stage
action** (new-prompt §5).

The fraction-field automorphism `adjacentFractionAction q` extends the stage
action `adjacentQuotientAction q`: on the image of `x ∈ A_{i+1}` it agrees with
the image of `adjacentQuotientAction q x`. -/
theorem adjacentFractionAction_algebraMap (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (q : AdjacentQuotient T i hi)
    (x : StageRing T (i+1)) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
    letI := FractionRing.liftAlgebra (StageRing T i) (FractionRing (StageRing T (i+1)))
    adjacentFractionAction T hi q (algebraMap (StageRing T (i+1)) (FractionRing (StageRing T (i+1))) x)
      = algebraMap (StageRing T (i+1)) (FractionRing (StageRing T (i+1)))
          (adjacentQuotientAction T hi q x) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
  haveI : Algebra (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  haveI : FaithfulSMul (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  exact fracAction_algebraMap (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi) q x

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
/-- **The adjacent fixed-field theorem** `Frac(A_{i+1})^{Q_i} = Frac(A_i)`
(new-prompt §6).

Specialization of `isInvariant_fractionRing` to the adjacent stage extension,
using `adjacent_isInvariant` (`A_i = A_{i+1}^{Q_i}`). -/
theorem adjacent_fraction_isInvariant (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
      MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
    letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
      adjacentQuotient_smulCommClass T hi
    letI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
    letI := FractionRing.liftAlgebra (StageRing T i) (FractionRing (StageRing T (i+1)))
    letI := fracMulSemiringAction (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)
    Algebra.IsInvariant (FractionRing (StageRing T i)) (FractionRing (StageRing T (i+1)))
      (AdjacentQuotient T i hi) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
  haveI : Algebra (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  haveI : FaithfulSMul (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  haveI : Algebra.IsInvariant (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi) :=
    adjacent_isInvariant T hi
  exact isInvariant_fractionRing (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)

/-- **Every stage ring is integrally closed** (new-prompt §4).

When `B` is an integrally closed domain, each stage `A_i = B^{H_i}` is integrally
closed, by the direct fixed-subring argument `isIntegrallyClosed_of_isInvariant`
applied to the finite group `H_i` acting on `B`. -/
theorem stage_isIntegrallyClosed (T : TwoGroupTower B G) [IsIntegrallyClosed B] (i : ℕ) :
    IsIntegrallyClosed (StageRing T i) := by
  haveI : Algebra.IsInvariant (StageRing T i) B (T.H i) :=
    ⟨fun b hb => ⟨⟨b, fun h => hb h⟩, rfl⟩⟩
  haveI : SMulCommClass (T.H i) (StageRing T i) B := by
    refine ⟨fun g a x => ?_⟩
    have ha : g • (algebraMap (StageRing T i) B a) = algebraMap (StageRing T i) B a := a.2 g
    simp only [Algebra.smul_def]
    rw [smul_mul', ha]
  haveI : FaithfulSMul (StageRing T i) B :=
    (faithfulSMul_iff_algebraMap_injective (StageRing T i) B).mpr Subtype.val_injective
  exact isIntegrallyClosed_of_isInvariant (StageRing T i) B (T.H i)

end TwoGroupTower

end VasiuICM.Verified
