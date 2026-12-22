import RequestProject.Reuse.AdjoinRootLiftHomCompat
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombinationPrime
import RequestProject.Verified.SectionedQuadraticNormalization
import RequestProject.Verified.KummerEtale

/-!
# The sectioned quadratic normalization is finite étale (protocol §1–6; deliverable 11)

This file completes Phase I of the sectioned quadratic stage of Vasiu's local
argument (`Va2_2003.tex` §6.8.1 / `GST_src/ST.tex` §8.2).  The verified result
`ActualSectionedQuadraticNormalizationData.sectioned_quadratic_squareclass_is_unramified`
shows that, from an `R`-algebra section `E → V`, the generic square class of a
degree-`2` cover lies in the *unit* class `z ∼ u` (`u ∈ Rˣ`).  Here we upgrade
that to genuine **finite étaleness** of `R → E`:

* `adjustedRoot_generates` (protocol §2) — the adjusted root `t = root/s` still
  generates the generic fibre `Frac(E) = Frac(R)(t)`.
* `exists_unit_squareRoot` (protocol §3) — the actual integral generator: an
  `e ∈ E` with `e² = u` whose image in `Frac(E)` generates `Frac(E)/Frac(R)`.
* `caseA_algebraMap_surjective` (trivial component `E = R`, protocol §5).
* `adjoinRoot_liftHom_injective` (protocol §4 Route A, the nontrivial quadratic
  case).
* `adjoin_singleton_eq_top_of_normal` (protocol §5) — the integral-closure step:
  `R[e] = E`.
* `sectioned_quadratic_normalization_isEtale` (deliverable 11) — the main result.

The tame Kummer algebra `R[T]/(T²-u)` is finite étale by the verified
`kummerAlgebra_isEtale_of_exponent_zero`; the theorem transports étaleness along
the `R`-algebra equivalence `R[T]/(T²-u) ≃ E` (or `R ≃ E` on the trivial
component).
-/

namespace VasiuICM.Verified

open scoped Classical
open Polynomial

section GenericFibre

variable {R E : Type*} [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
  [Algebra R E] [FaithfulSMul R E]

/-
**The adjusted root still generates the generic fibre** (protocol §2).

Given the generic quadratic data with `root² = z` and a square-class presentation
`z = (algebraMap R _ c)·s²` with `s ≠ 0`, the adjusted root
`t = root·(algebraMap s)⁻¹` still generates `Frac(E)` over `Frac(R)`:
`Frac(E) = Frac(R)(t)`.  Indeed `root = t·(algebraMap s)` with `algebraMap s` in
the base field, so `root ∈ Frac(R)(t)`; since `root` generates, so does `t`.
-/
theorem adjustedRoot_generates
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    {s : FractionRing R} (hs : s ≠ 0)
    (t : FractionRing E)
    (ht_def :
      t = Q.root * (algebraMap (FractionRing R) (FractionRing E) s)⁻¹) :
    Algebra.adjoin (FractionRing R) {t} = ⊤ := by
  refine' top_le_iff.mp _;
  rw [ ← Q.generates, Algebra.adjoin_le_iff ];
  simp +decide [ ht_def, Algebra.adjoin_singleton_eq_range_aeval ];
  refine' ⟨ Polynomial.C s * Polynomial.X, _ ⟩ ; simp +decide [ hs ];
  rw [ mul_left_comm, mul_inv_cancel₀ ( by simpa [ hs ] ), mul_one ]

end GenericFibre

section Extraction

variable {V R E : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing E] [IsDomain E]
  [Algebra R V] [Algebra R E] [FaithfulSMul R E]

/-
**The actual integral generator** (protocol §3).

From actual sectioned quadratic normalization data, there is a unit `u ∈ Rˣ` and
an integral element `e ∈ E` with `e² = u` (as elements of `E`, via
`algebraMap R E`) whose image in `Frac(E)` generates `Frac(E)` over `Frac(R)`.

This packages `sectioned_quadratic_squareclass_is_unramified` (the unit square
class `z = u·s²`), `exists_adjustedRoot` (the adjusted root `t` with `t² = u`),
`adjustedRoot_mem_normalization` (normality pulls `t` into `E`) and
`adjustedRoot_generates` (the generator statement).
-/
theorem exists_unit_squareRoot
    (D : ActualSectionedQuadraticNormalizationData V R E) :
    ∃ (u : Rˣ) (e : E),
      e ^ 2 = algebraMap R E (u : R) ∧
      Algebra.adjoin (FractionRing R) {algebraMap E (FractionRing E) e} = ⊤ := by
  obtain ⟨u, s, hz⟩ := D.sectioned_quadratic_squareclass_is_unramified;
  obtain ⟨t, ht⟩ : ∃ t : FractionRing E, t ^ 2 = algebraMap E (FractionRing E) (algebraMap R E u) ∧ t = D.genericQuadratic.root * (algebraMap (FractionRing R) (FractionRing E) s)⁻¹ := by
    by_cases hs : s = 0 <;> simp_all +decide;
    · exact absurd hz D.genericQuadratic.z_ne_zero;
    · have := D.genericQuadratic.root_sq; simp_all +decide [ mul_pow, mul_assoc, mul_comm, mul_left_comm ] ;
      simp +decide [ Algebra.algebraMap_eq_smul_one ];
  obtain ⟨e, he⟩ : ∃ e : E, algebraMap E (FractionRing E) e = t := by
    apply_rules [ adjustedRoot_mem_normalization ];
    exacts [ ht.1, D.normalE ];
  refine' ⟨ u, e, _, _ ⟩;
  · exact ( IsFractionRing.injective E ( FractionRing E ) ) ( by aesop );
  · convert adjustedRoot_generates D.genericQuadratic _ t _;
    exact s;
    · intro hs; simp_all +decide [ D.genericQuadratic.z_ne_zero ] ;
    · exact ht.2

end Extraction

section CaseA

variable {R E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]

/-
**Trivial component: the base map is surjective** (protocol §5, `E = R`).

If the generic generator's image `algebraMap E (Frac E) e` lies in the image of
`Frac(R)` (equivalently, `e` comes from `R`), then the generic extension is
trivial (`Frac(E) = Frac(R)`), and, since `E` is integral over the integrally
closed ring `R`, the structure map `R → E` is surjective.
-/
theorem caseA_algebraMap_surjective
    (hInt : Algebra.IsIntegral R E)
    {e : E}
    (hgen : Algebra.adjoin (FractionRing R)
      {algebraMap E (FractionRing E) e} = ⊤)
    (hb : ∃ r : R, algebraMap R E r = e) :
    Function.Surjective (algebraMap R E) := by
  obtain ⟨ r, rfl ⟩ := hb;
  have h_frac_eq : ∀ y : E, (algebraMap E (FractionRing E)) y ∈ (⊥ : Subalgebra (FractionRing R) (FractionRing E)) := by
    intro y;
    have h_mem_bot : (algebraMap E (FractionRing E)) ((algebraMap R E) r) ∈ (⊥ : Subalgebra (FractionRing R) (FractionRing E)) := by
      simp +decide [ ← IsScalarTower.algebraMap_apply ];
      exact ⟨ algebraMap R ( FractionRing R ) r, by simp +decide [ IsScalarTower.algebraMap_apply R ( FractionRing R ) ( FractionRing E ) ] ⟩;
    rw [ eq_top_iff ] at hgen;
    exact hgen ( Algebra.mem_top : ( algebraMap E ( FractionRing E ) ) y ∈ ⊤ ) |> fun h => Algebra.adjoin_le ( Set.singleton_subset_iff.mpr h_mem_bot ) h;
  intro y
  obtain ⟨w, hw⟩ := h_frac_eq y
  obtain ⟨r', hr'⟩ : ∃ r' : R, (algebraMap R (FractionRing R)) r' = w := by
    have h_int : IsIntegral R w := by
      have hw_integral : IsIntegral R (algebraMap E (FractionRing E) y) := by
        exact IsIntegral.algebraMap ( hInt.isIntegral y );
      obtain ⟨ p, hp ⟩ := hw_integral;
      refine' ⟨ p, hp.1, _ ⟩;
      rw [ Polynomial.eval₂_eq_sum_range ] at *;
      convert hp.2 using 1;
      simp +decide [ Algebra.ofId_apply, IsScalarTower.algebraMap_apply R ( FractionRing R ) ( FractionRing E ) ];
      simp +decide [ ← map_sum, ← map_mul, ← map_pow, ← hw ];
    convert IsIntegrallyClosed.isIntegral_iff.mp h_int
  have hy : y = (algebraMap R E) r' := by
    have hy : (algebraMap E (FractionRing E)) y = (algebraMap E (FractionRing E)) (algebraMap R E r') := by
      rw [← IsScalarTower.algebraMap_apply R E (FractionRing E),
        IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing E), hr']
      first | exact hw.symm | exact hw
    exact IsFractionRing.injective E ( FractionRing E ) hy
  use r';
  exact hy.symm

end CaseA

section CaseB

variable {R E : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]

/-
**The generic generator is not defined over the base** (protocol §4, descent).

If `e ∈ E` is integral over `R` and its image in `Frac(E)` lies in the image of
`Frac(R)`, then, since `R` is integrally closed, `e` already comes from `R`.
Contrapositive of the hypothesis `hb : e ∉ image R`, packaged as a reusable
descent lemma used both for injectivity and for the integral-closure step.
-/
theorem generator_not_in_base
    {e : E} (hInt_e : IsIntegral R e)
    (hb : ¬ ∃ r : R, algebraMap R E r = e) :
    ¬ ∃ w : FractionRing R,
      algebraMap (FractionRing R) (FractionRing E) w
        = algebraMap E (FractionRing E) e := by
  contrapose! hb;
  obtain ⟨ w, hw ⟩ := hb
  have h_integral : IsIntegral R w := by
    have hw_int : IsIntegral R (algebraMap (FractionRing R) (FractionRing E) w) := by
      rw [hw];
      obtain ⟨ p, hp ⟩ := hInt_e;
      refine' ⟨ p, hp.1, _ ⟩;
      simpa [ Polynomial.eval₂_eq_sum_range ] using! congr_arg ( algebraMap E ( FractionRing E ) ) hp.2;
    obtain ⟨ p, hp ⟩ := hw_int;
    refine' ⟨ p, hp.1, _ ⟩;
    have h_eval : algebraMap (FractionRing R) (FractionRing E) (eval₂ (algebraMap R (FractionRing R)) w p) = eval₂ (algebraMap R (FractionRing E)) (algebraMap (FractionRing R) (FractionRing E) w) p := by
      simp +decide [ Polynomial.eval₂_eq_sum_range ];
      simp +decide [ ← IsScalarTower.algebraMap_apply ];
    aesop
  have h_image : ∃ r : R, algebraMap R (FractionRing R) r = w := by
    convert IsIntegrallyClosed.isIntegral_iff.mp h_integral
  obtain ⟨ r, hr ⟩ := h_image
  use r
  have h_eq : algebraMap R (FractionRing E) r = algebraMap E (FractionRing E) e := by
    rw [ ← hw, ← hr, ← IsScalarTower.algebraMap_apply ]
  exact (by
  exact ( IsFractionRing.injective E ( FractionRing E ) ) h_eq)

/-
**`{1, e}` is `R`-linearly independent in the nontrivial case** (protocol §4).

In the nontrivial quadratic case, if `algebraMap R E a + algebraMap R E b · e = 0`
with `a, b ∈ R`, then `a = b = 0`.  Otherwise `b ≠ 0` gives
`e = -a/b ∈ Frac(R)`, contradicting `generator_not_in_base`.
-/
theorem one_e_linearIndependent
    {e : E} (hInt_e : IsIntegral R e)
    (hb : ¬ ∃ r : R, algebraMap R E r = e)
    {a b : R} (hab : algebraMap R E a + algebraMap R E b * e = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0 <;> simp_all +decide;
  apply generator_not_in_base hInt_e;
  · tauto;
  · use - (algebraMap R (FractionRing R) a) / (algebraMap R (FractionRing R) b);
    rw [ map_div₀, map_neg, div_eq_iff ];
    · apply_fun algebraMap E ( FractionRing E ) at hab;
      simp_all +decide [ mul_comm, ← IsScalarTower.algebraMap_apply ];
      linear_combination' -hab;
    · simp +decide [ hb, IsFractionRing.to_map_eq_zero_iff ]

/-
**Injectivity of the evaluation map** (protocol §4, Route A).

In the nontrivial quadratic case (`e` is not the image of any `r ∈ R`), the
`R`-algebra homomorphism `R[T]/(T²-u) → E`, `T ↦ e`, is injective.  Every element
of `AdjoinRoot (X²-u)` is `mk (C a + C b·X)` for unique `a, b ∈ R`, and the map
sends it to `algebraMap a + algebraMap b · e`; injectivity is exactly the
`R`-linear independence of `{1, e}` (`one_e_linearIndependent`).
-/
theorem adjoinRoot_liftHom_injective
    {u : Rˣ} {e : E} (he : e ^ 2 = algebraMap R E (u : R))
    (haeval : (aeval e) (X ^ 2 - C (u : R)) = 0)
    (hb : ¬ ∃ r : R, algebraMap R E r = e) :
    Function.Injective (AdjoinRoot.liftHom (X ^ 2 - C (u : R)) e haeval) := by
  intro x y hxy
  obtain ⟨a, b, hx⟩ : ∃ a b : R, AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C (u : R)) (Polynomial.C a + Polynomial.C b * Polynomial.X) = x := by
    obtain ⟨ p, rfl ⟩ := AdjoinRoot.mk_surjective x;
    -- Write $p$ as $q(X^2 - u) + r$ where $\deg(r) < 2$.
    obtain ⟨q, r, hr⟩ : ∃ q r : Polynomial R, p = q * (Polynomial.X ^ 2 - Polynomial.C (u : R)) + r ∧ r.degree < 2 := by
      refine' ⟨ p /ₘ ( Polynomial.X ^ 2 - Polynomial.C ( u : R ) ), p %ₘ ( Polynomial.X ^ 2 - Polynomial.C ( u : R ) ), _, _ ⟩;
      · rw [ mul_comm, add_comm, Polynomial.modByMonic_add_div p _ ];
      · convert Polynomial.degree_modByMonic_lt p _;
        · rw [ Polynomial.degree_sub_C ] <;> norm_num;
        · rw [ Polynomial.Monic, Polynomial.leadingCoeff_X_pow_sub_C ] ; norm_num;
    -- Since $\deg(r) < 2$, we can write $r$ as $r = a + bX$ for some $a, b \in R$.
    obtain ⟨a, b, hr⟩ : ∃ a b : R, r = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      erw [ Polynomial.degree_lt_iff_coeff_zero ] at hr;
      exact ⟨ r.coeff 0, r.coeff 1, Polynomial.ext fun n => by rcases n with ( _ | _ | _ | n ) <;> simp +decide [ Polynomial.coeff_eq_zero_of_natDegree_lt, hr.2 ] ⟩;
    aesop
  obtain ⟨c, d, hy⟩ : ∃ c d : R, AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C (u : R)) (Polynomial.C c + Polynomial.C d * Polynomial.X) = y := by
    obtain ⟨ p, rfl ⟩ := AdjoinRoot.mk_surjective y;
    -- By definition of polynomial division, we can write $p$ as $q(X^2 - u) + r$ where $\deg(r) < 2$.
    obtain ⟨q, r, hr⟩ : ∃ q r : R[X], p = q * (Polynomial.X ^ 2 - Polynomial.C (u : R)) + r ∧ r.degree < 2 := by
      use p /ₘ (Polynomial.X ^ 2 - Polynomial.C (u : R)), p %ₘ (Polynomial.X ^ 2 - Polynomial.C (u : R));
      exact ⟨ by rw [ mul_comm, add_comm, Polynomial.modByMonic_add_div p _ ], Polynomial.degree_modByMonic_lt p ( Polynomial.Monic.def.mpr <| by erw [ Polynomial.leadingCoeff_X_pow_sub_C ] ; norm_num ) |> fun h => h.trans_le <| by erw [ Polynomial.degree_X_pow_sub_C ] <;> norm_num ⟩;
    -- Since $\deg(r) < 2$, we can write $r$ as $r = a + bX$ for some $a, b \in R$.
    obtain ⟨a, b, hr⟩ : ∃ a b : R, r = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      erw [ Polynomial.degree_lt_iff_coeff_zero ] at hr;
      exact ⟨ r.coeff 0, r.coeff 1, Polynomial.ext fun n => by rcases n with ( _ | _ | _ | n ) <;> simp +decide [ Polynomial.coeff_eq_zero_of_natDegree_lt, hr.2 ] ⟩;
    use a, b; aesop;
  have h_eq : algebraMap R E (a - c) + algebraMap R E (b - d) * e = 0 := by
    convert sub_eq_zero.mpr hxy using 1 ; simp +decide [ hx.symm, hy.symm, AdjoinRoot.liftHom ] ; ring;
  have := one_e_linearIndependent ( show IsIntegral R e from ?_ ) hb h_eq;
  · simp_all +decide [ sub_eq_iff_eq_add ];
  · refine' ⟨ Polynomial.X ^ 2 - Polynomial.C ( u : R ), _, _ ⟩;
    · erw [ Polynomial.Monic, Polynomial.leadingCoeff_X_pow_sub_C ] ; norm_num;
    · exact haeval

/-
**Coordinate representation of a generic element** (protocol §5).

Since `e` generates `Frac(E)` over `Frac(R)` and `e² ∈ R`, the fraction field
`Frac(E)` is spanned over `Frac(R)` by `{1, e}`: every `x ∈ E` has
`algebraMap E (Frac E) x = a + b·(algebraMap E (Frac E) e)` for some
`a, b ∈ Frac(R)`.
-/
theorem exists_fractionRing_coords
    {u : Rˣ} {e : E} (he : e ^ 2 = algebraMap R E (u : R))
    (hgen : Algebra.adjoin (FractionRing R)
      {algebraMap E (FractionRing E) e} = ⊤)
    (x : E) :
    ∃ a b : FractionRing R,
      algebraMap E (FractionRing E) x
        = algebraMap (FractionRing R) (FractionRing E) a
          + algebraMap (FractionRing R) (FractionRing E) b
            * algebraMap E (FractionRing E) e := by
  have h_ind : ∀ w ∈ Algebra.adjoin (FractionRing R) {(algebraMap E (FractionRing E)) e}, ∃ a b : FractionRing R, w = (algebraMap (FractionRing R) (FractionRing E)) a + (algebraMap (FractionRing R) (FractionRing E)) b * (algebraMap E (FractionRing E)) e := by
    intro w hw
    induction' hw using Algebra.adjoin_induction with w hw ihw;
    · exact ⟨ 0, 1, by aesop ⟩;
    · exact ⟨ ihw, 0, by simp +decide ⟩;
    · case _ hx hy => obtain ⟨ a, b, rfl ⟩ := hx; obtain ⟨ c, d, rfl ⟩ := hy; exact ⟨ a + c, b + d, by simp +decide [ add_mul, mul_add, add_assoc, add_left_comm, add_comm ] ⟩ ;
    · rename_i hx hy;
      rcases hx with ⟨ a, b, rfl ⟩ ; rcases hy with ⟨ c, d, rfl ⟩ ; use a * c + b * d * algebraMap R ( FractionRing R ) u, a * d + b * c; ring;
      rw [ show ( algebraMap E ( FractionRing E ) ) e ^ 2 = algebraMap E ( FractionRing E ) ( e ^ 2 ) by rw [ map_pow ] ] ; rw [ he ] ; simp +decide [ mul_assoc, mul_comm, mul_left_comm ] ; ring;
      simp +decide [ ← IsScalarTower.algebraMap_apply ];
  exact h_ind _ ( hgen.symm ▸ Algebra.mem_top )

/-
**An element with a linear minimal polynomial lies in the base field.**

General helper: over a field `K`, if `X` in a nontrivial `K`-algebra `L` is
integral over `K` and `natDegree (minpoly K X) ≤ 1`, then `X = algebraMap K L c`
for some `c`.  (The minimal polynomial is monic of degree exactly `1`, namely
`Y - C c`, and `X` is its root.)
-/
theorem mem_base_of_natDegree_minpoly_le_one
    {K L : Type*} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]
    {X : L} (hX : IsIntegral K X)
    (hdeg : (minpoly K X).natDegree ≤ 1) :
    ∃ c : K, algebraMap K L c = X := by
  interval_cases _ : Polynomial.natDegree ( minpoly K X ) <;> simp_all +decide [ Polynomial.coeff_eq_zero_of_natDegree_lt ];
  · have := minpoly.monic hX; simp_all +decide [ Polynomial.natDegree_eq_zero_iff_degree_le_zero ] ;
    have := minpoly.aeval K X; aesop;
  · -- Since the minimal polynomial is monic and degree 1, it must be of the form $X + C c$.
    obtain ⟨c, hc⟩ : ∃ c : K, minpoly K X = Polynomial.X + Polynomial.C c := by
      rw [ Polynomial.eq_X_add_C_of_natDegree_le_one ( le_of_eq ‹Polynomial.natDegree ( minpoly K X ) = 1› ) ];
      have := minpoly.monic hX; rw [ Polynomial.Monic.def, Polynomial.leadingCoeff, ‹Polynomial.natDegree ( minpoly K X ) = 1› ] at this; aesop;
    have := minpoly.aeval K X; simp_all +decide [ add_eq_zero_iff_eq_neg ] ;
    exact ⟨ -c, by simp +decide ⟩

/-
**The minimal polynomial of a genuine quadratic element** (protocol §5).

In the nontrivial quadratic case (`b ≠ 0`, `e ∉ image R`), the minimal polynomial
over `Frac(R)` of `algebraMap E (Frac E) x` (where `x = a + b·e`) is the explicit
monic quadratic `Y² - (2a)Y + (a² - b²u)`.  This is the trace/norm polynomial;
its degree is `2` because `x` is not in the base (`generator_not_in_base` +
`mem_base_of_natDegree_minpoly_le_one`), and it divides that polynomial.
-/
set_option maxHeartbeats 1000000 in
theorem minpoly_frac_eq_quad
    {u : Rˣ} {e : E} (he : e ^ 2 = algebraMap R E (u : R))
    (hInt_e : IsIntegral R e)
    (hb : ¬ ∃ r : R, algebraMap R E r = e)
    {x : E} {a b : FractionRing R}
    (hInt_x : IsIntegral R x) (hbne : b ≠ 0)
    (hx : algebraMap E (FractionRing E) x
        = algebraMap (FractionRing R) (FractionRing E) a
          + algebraMap (FractionRing R) (FractionRing E) b
            * algebraMap E (FractionRing E) e) :
    minpoly (FractionRing R) (algebraMap E (FractionRing E) x)
      = X ^ 2 - C (2 * a) * X
        + C (a ^ 2 - b ^ 2 * algebraMap R (FractionRing R) (u : R)) := by
  refine' Eq.symm ( minpoly.eq_of_irreducible_of_monic _ _ _ );
  · have h_no_roots : ∀ (r : FractionRing R), Polynomial.eval r (Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (a ^ 2 - b ^ 2 * (algebraMap R (FractionRing R) u))) ≠ 0 := by
      intro r hr
      have h_eq : (algebraMap (FractionRing R) (FractionRing E) r) = (algebraMap (FractionRing R) (FractionRing E) a) + (algebraMap (FractionRing R) (FractionRing E) b) * (algebraMap E (FractionRing E) e) ∨ (algebraMap (FractionRing R) (FractionRing E) r) = (algebraMap (FractionRing R) (FractionRing E) a) - (algebraMap (FractionRing R) (FractionRing E) b) * (algebraMap E (FractionRing E) e) := by
        have h_eq : (algebraMap (FractionRing R) (FractionRing E) r - (algebraMap (FractionRing R) (FractionRing E) a + algebraMap (FractionRing R) (FractionRing E) b * algebraMap E (FractionRing E) e)) * (algebraMap (FractionRing R) (FractionRing E) r - (algebraMap (FractionRing R) (FractionRing E) a - algebraMap (FractionRing R) (FractionRing E) b * algebraMap E (FractionRing E) e)) = 0 := by
          convert congr_arg ( algebraMap ( FractionRing R ) ( FractionRing E ) ) hr using 1 ; norm_num ; ring;
          · erw [ show ( algebraMap ( FractionRing R ) ( FractionRing E ) ) 2 = 2 by exact map_ofNat _ _ ] ; norm_num [ ← map_pow, he ];
            exact Or.inl ( by erw [ IsScalarTower.algebraMap_apply R E ( FractionRing E ), IsScalarTower.algebraMap_apply R ( FractionRing R ) ( FractionRing E ) ] );
          · simp +decide;
        simpa only [ mul_eq_zero, sub_eq_zero ] using! h_eq;
      have h_contra : ∃ w : FractionRing R, algebraMap (FractionRing R) (FractionRing E) w = algebraMap E (FractionRing E) e := by
        cases' h_eq with h_eq h_eq <;> [ refine' ⟨ ( r - a ) / b, _ ⟩ ; refine' ⟨ ( a - r ) / b, _ ⟩ ] <;> simp_all +decide [ mul_div_cancel₀ ];
      exact generator_not_in_base hInt_e hb h_contra;
    constructor;
    · rw [ Polynomial.isUnit_iff ];
      rintro ⟨ r, hr, hr' ⟩;
      replace hr' := congr_arg ( fun p => Polynomial.coeff p 2 ) hr'; simp_all +decide [ Polynomial.coeff_eq_zero_of_natDegree_lt ] ;
    · intro p q hpq
      have h_deg : p.degree + q.degree = 2 := by
        rw [ ← Polynomial.degree_mul, ← hpq, Polynomial.degree_add_C ] <;> rw [ Polynomial.degree_sub_eq_left_of_degree_lt ] <;> norm_num; all_goals exact lt_of_le_of_lt ( add_le_add_three ( Polynomial.degree_C_le ) ( Polynomial.degree_C_le ) le_rfl ) ( by norm_num );
      by_cases hp : p.degree = 0 <;> by_cases hq : q.degree = 0 <;> simp_all +decide [ Polynomial.isUnit_iff_degree_eq_zero ];
      -- Since $p$ and $q$ are non-constant polynomials with degrees adding up to 2, they must both be linear.
      have h_linear : p.degree = 1 ∧ q.degree = 1 := by
        rw [ Polynomial.degree_eq_natDegree ( show p ≠ 0 from fun h => by simp +decide [ h ] at h_deg ), Polynomial.degree_eq_natDegree ( show q ≠ 0 from fun h => by simp +decide [ h ] at h_deg ) ] at * ; norm_cast at * ; exact ⟨ by omega, by omega ⟩;
      obtain ⟨r, hr⟩ : ∃ r : FractionRing R, p.eval r = 0 := by
        exact Polynomial.exists_root_of_degree_eq_one h_linear.1;
      replace hpq := congr_arg ( Polynomial.eval r ) hpq; simp_all +decide ;
  · simp_all +decide [ Polynomial.aeval_def ];
    erw [ show ( algebraMap ( FractionRing R ) ( FractionRing E ) ) 2 = 2 by exact map_ofNat _ _ ] ; ring;
    simp +decide [ ← map_pow, ← map_mul, ← map_add, he ];
    simp +decide [ Algebra.algebraMap_eq_smul_one ];
  · rw [ Polynomial.Monic, Polynomial.leadingCoeff ];
    rw [ Polynomial.natDegree_add_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt ] <;> by_cases ha : a = 0 <;> simp +decide [ ha ];
    · rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] ; simp +decide [ hbne ];
    · simp +decide [ sq, Polynomial.coeff_C ];
    · by_cases h : ( 2 : FractionRing R ) * a = 0 <;> simp_all +decide [ Polynomial.natDegree_mul' ]

/-
**The coordinates of an integral element are integral** (protocol §5).

If `x ∈ E` is integral over `R` with coordinates `x = a + b·e` (`a, b ∈ Frac(R)`)
relative to the generic basis `{1, e}`, then `a, b` come from `R`.  Proof via the
minimal polynomial of `algebraMap E (Frac E) x` over `Frac(R)`: it has degree `1`
or `2` and, since `R` is integrally closed, coefficients in `R`.  The trace `2a`
is in `R`, so `a ∈ R` (as `2 ∈ Rˣ`); the norm gives `b²u ∈ R`, so `b² ∈ R` and
`b ∈ R`.  The degree-`1` case forces `b = 0` and `x ∈ R`.
-/
set_option maxHeartbeats 1000000 in
theorem coords_mem_range
    (hTwo : IsUnit (2 : R))
    {u : Rˣ} {e : E} (he : e ^ 2 = algebraMap R E (u : R))
    (hInt_e : IsIntegral R e)
    (hb : ¬ ∃ r : R, algebraMap R E r = e)
    {x : E} {a b : FractionRing R}
    (hInt_x : IsIntegral R x)
    (hx : algebraMap E (FractionRing E) x
        = algebraMap (FractionRing R) (FractionRing E) a
          + algebraMap (FractionRing R) (FractionRing E) b
            * algebraMap E (FractionRing E) e) :
    (∃ ra : R, algebraMap R (FractionRing R) ra = a) ∧
    (∃ rb : R, algebraMap R (FractionRing R) rb = b) := by
  by_cases hbne : b = 0;
  · obtain ⟨ p, hp ⟩ := hInt_x;
    have h_eval : p.eval₂ (algebraMap R (FractionRing R)) a = 0 := by
      have h_eval : p.eval₂ (algebraMap R (FractionRing E)) (algebraMap E (FractionRing E) x) = 0 := by
        simpa [ Polynomial.eval₂_eq_sum_range ] using! congr_arg ( algebraMap E ( FractionRing E ) ) hp.2;
      convert h_eval using 1;
      simp +decide [ Polynomial.eval₂_eq_sum_range, IsScalarTower.algebraMap_eq R ( FractionRing R ) ( FractionRing E ) ];
      simp +decide [ ← map_sum, ← map_mul, ← map_pow, hx, hbne ];
    exact ⟨ IsIntegrallyClosed.isIntegral_iff.mp ( show IsIntegral R a from ⟨ p, hp.1, h_eval ⟩ ), 0, by simp +decide [ hbne ] ⟩;
  · have h_coeff : (minpoly (FractionRing R) (algebraMap E (FractionRing E) x)).coeff 1 ∈ Set.range (algebraMap R (FractionRing R)) ∧ (minpoly (FractionRing R) (algebraMap E (FractionRing E) x)).coeff 0 ∈ Set.range (algebraMap R (FractionRing R)) := by
      have h_coeff : minpoly (FractionRing R) (algebraMap E (FractionRing E) x) = (minpoly R x).map (algebraMap R (FractionRing R)) := by
        convert minpoly.isIntegrallyClosed_eq_field_fractions ( FractionRing R ) ( FractionRing E ) hInt_x using 1;
      simp +decide [ h_coeff, Polynomial.coeff_map ];
    have h_a : ∃ ra : R, algebraMap R (FractionRing R) ra = a := by
      obtain ⟨ra, hra⟩ : ∃ ra : R, algebraMap R (FractionRing R) ra = -2 * a := by
        have h_a : (minpoly (FractionRing R) (algebraMap E (FractionRing E) x)).coeff 1 = -2 * a := by
          rw [ minpoly_frac_eq_quad he hInt_e hb hInt_x hbne hx ] ; norm_num [ Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C ] ; ring;
          simp +decide [ sq, Polynomial.coeff_C ];
        exact h_a ▸ h_coeff.1;
      obtain ⟨ s, hs ⟩ := hTwo.exists_left_inv; use -s * ra; simp +decide [ *, mul_assoc, mul_left_comm ] ;
      replace hs := congr_arg ( algebraMap R ( FractionRing R ) ) hs; simp_all +decide [ mul_assoc, mul_comm, mul_left_comm ] ;
      erw [ map_ofNat ] at hs; linear_combination' hs * a;
    have h_b : ∃ rb : R, algebraMap R (FractionRing R) rb = b := by
      have h_b_sq : ∃ rb : R, algebraMap R (FractionRing R) rb = b ^ 2 := by
        have h_b_sq : ∃ rb : R, algebraMap R (FractionRing R) rb = a ^ 2 - b ^ 2 * algebraMap R (FractionRing R) (u : R) := by
          convert h_coeff.2 using 1;
          rw [ minpoly_frac_eq_quad he hInt_e hb hInt_x hbne hx ] ; simp +decide [ Polynomial.coeff_zero_eq_eval_zero ];
        obtain ⟨ rb, hrb ⟩ := h_b_sq
        obtain ⟨ ra, hra ⟩ := h_a
        use (ra ^ 2 - rb) * u.inv
        simp [hra, hrb];
      -- (Mathlib v4.31.0) `grind +suggestions` no longer finds this: `b` is integral over the
      -- integrally closed `R` as a root of `X ^ 2 - rb`.
      obtain ⟨rb, hrb⟩ := h_b_sq
      have hint : IsIntegral R b := ⟨Polynomial.X ^ 2 - Polynomial.C rb,
        Polynomial.monic_X_pow_sub_C rb (by norm_num), by simp [hrb]⟩
      exact IsIntegrallyClosed.isIntegral_iff.mp hint
    exact ⟨h_a, h_b⟩

/-- **`R[e] = E`: the integral-closure step** (protocol §5).

In the nontrivial quadratic case, `R[e]` equals all of `E`.  For `x ∈ E`
(integral over `R`), `exists_fractionRing_coords` gives coordinates
`x = a + b·e`, and `coords_mem_range` shows `a, b ∈ R`; injectivity of
`algebraMap E (Frac E)` then places `x` in `Algebra.adjoin R {e}`. -/
theorem adjoin_singleton_eq_top_of_normal
    (hInt : Algebra.IsIntegral R E)
    (hTwo : IsUnit (2 : R))
    {u : Rˣ} {e : E} (he : e ^ 2 = algebraMap R E (u : R))
    (hgen : Algebra.adjoin (FractionRing R)
      {algebraMap E (FractionRing E) e} = ⊤)
    (hb : ¬ ∃ r : R, algebraMap R E r = e) :
    Algebra.adjoin R ({e} : Set E) = ⊤ := by
  have hInt_e : IsIntegral R e :=
    ⟨X ^ 2 - C (u : R), monic_X_pow_sub_C _ (by norm_num), by
      simpa [sub_eq_zero] using! he⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, b, hx⟩ := exists_fractionRing_coords he hgen x
  obtain ⟨⟨ra, hra⟩, ⟨rb, hrb⟩⟩ :=
    coords_mem_range hTwo he hInt_e hb (hInt.isIntegral x) hx
  have hxe : x = algebraMap R E ra + algebraMap R E rb * e := by
    apply IsFractionRing.injective E (FractionRing E)
    rw [hx, map_add, map_mul, ← hra, ← hrb,
      ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing E),
      ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing E),
      IsScalarTower.algebraMap_apply R E (FractionRing E) ra,
      IsScalarTower.algebraMap_apply R E (FractionRing E) rb]
  rw [hxe]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_singleton _)))

end CaseB


section Main

variable {V R E : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing E] [IsDomain E]
  [Algebra R V] [Algebra R E] [FaithfulSMul R E]

/-
**The range of the evaluation map is `R[e]`.**  Helper for surjectivity: the
image of `T ↦ e` is the subalgebra generated by `e`.
-/
theorem adjoinRoot_liftHom_range
    {u : Rˣ} {e : E} (haeval : (aeval e) (X ^ 2 - C (u : R)) = 0) :
    (AdjoinRoot.liftHom (X ^ 2 - C (u : R)) e haeval).range
      = Algebra.adjoin R ({e} : Set E) := by
  ext x;
  simp +decide [ Algebra.adjoin_singleton_eq_range_aeval ];
  constructor <;> rintro ⟨ p, rfl ⟩;
  · induction p using AdjoinRoot.induction_on;
    aesop;
  · exact ⟨ AdjoinRoot.mk _ p, rfl ⟩

/-- **Phase I main theorem (deliverable 11): the sectioned quadratic
normalization is finite étale.**

From actual sectioned quadratic normalization data (`Va2_2003.tex` §6.8.1) and
`2 ∈ Rˣ`, the cover `R → E` is étale.  Combined with `D.finite`
(module-finiteness) this is Vasiu's *finite étale* conclusion.

Proof.  `exists_unit_squareRoot` produces `u ∈ Rˣ` and `e ∈ E` with `e² = u` such
that `e` generates the generic fibre.  If `e` comes from `R`, the extension is
trivial and `R ≃ E` (`caseA_algebraMap_surjective`), which is étale.  Otherwise
`R[T]/(T²-u) ≃ E` via `T ↦ e` (`adjoinRoot_liftHom_injective` +
`adjoin_singleton_eq_top_of_normal`), and `R[T]/(T²-u)` is finite étale
(`kummerAlgebra_isEtale_of_exponent_zero`, since `2, u ∈ Rˣ`); étaleness
transports along the equivalence. -/
theorem sectioned_quadratic_normalization_isEtale
    (D : ActualSectionedQuadraticNormalizationData V R E)
    (hTwo : IsUnit (2 : R)) :
    Algebra.Etale R E := by
  haveI := D.finite
  have hInt : Algebra.IsIntegral R E := Algebra.IsIntegral.of_finite R E
  haveI : IsIntegrallyClosed R := inferInstance
  obtain ⟨u, e, he, hgen⟩ := exists_unit_squareRoot D
  by_cases hb : ∃ r : R, algebraMap R E r = e
  · -- Trivial component: `R ≃ E`.
    have hsurj : Function.Surjective (algebraMap R E) :=
      caseA_algebraMap_surjective hInt hgen hb
    have hbij : Function.Bijective (algebraMap R E) :=
      ⟨FaithfulSMul.algebraMap_injective R E, hsurj⟩
    have e0 : R ≃ₐ[R] E := AlgEquiv.ofBijective (Algebra.ofId R E) hbij
    exact Algebra.Etale.of_equiv e0
  · -- Nontrivial quadratic component: `R[T]/(T²-u) ≃ E`.
    have haeval : (aeval e) (X ^ 2 - C (u : R)) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, he, sub_self]
    have hinj : Function.Injective
        (AdjoinRoot.liftHom (X ^ 2 - C (u : R)) e haeval) :=
      adjoinRoot_liftHom_injective he haeval hb
    have htop : Algebra.adjoin R ({e} : Set E) = ⊤ :=
      adjoin_singleton_eq_top_of_normal hInt hTwo he hgen hb
    have hsurj : Function.Surjective
        (AdjoinRoot.liftHom (X ^ 2 - C (u : R)) e haeval) := by
      rw [← AlgHom.range_eq_top, adjoinRoot_liftHom_range haeval, htop]
    have hEtaleK : Algebra.Etale R (AdjoinRoot (X ^ 2 - C (u : R))) :=
      kummerAlgebra_isEtale_of_exponent_zero u.isUnit (by norm_num)
        (by simpa using! hTwo)
    exact Algebra.Etale.of_equiv
      (AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩)

end Main

end VasiuICM.Verified