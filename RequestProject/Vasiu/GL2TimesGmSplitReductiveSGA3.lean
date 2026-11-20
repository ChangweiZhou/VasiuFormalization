import RequestProject.Concrete.ReductiveGroupSchemeSGA3
import RequestProject.Vasiu.GL2TimesGmSplitReductive
import RequestProject.Vasiu.StandardModularTargetGeometricReductivity

/-!
# `GL₂ × 𝔾ₘ` over `ℤ_(p)` is split reductive in the strong sense

The exact integral target model
`FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp` (the
represented `GL₂ × 𝔾ₘ` over `ℤ_(p)`) satisfies the strong predicate
`AffineGroupHopf.IsSplitReductiveSGA3`:

* the weighted root-generation datum is
  `GL2TimesGmSplitReductive.splitReductiveDatum` (rank-three torus, roots
  `±(0, 1, -1)`);
* smoothness is `standardToricTargetModel_isSmooth`;
* reductive geometric fibres are
  `StandardModularTargetGeometricReductivity.exactTarget_hasIntrinsicReductiveGeometricFibres`;
* the root datum is the `A₁` datum on `{α, -α}` with coroot
  `α^∨ = e₁^* - e₂^*`, so `⟨α, α^∨⟩ = 2`.

The coroot is only an abstract cocharacter here (see the module docstring of
`RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean` for what the strong
predicate still omits relative to SGA 3 XXII).
-/

namespace VasiuICM

namespace GL2TimesGmSGA3

open AffineGroupHopf

/-- The coroot `e₁^* - e₂^*` of the root `α = (0, 1, -1)`. -/
noncomputable def upperCoroot : Module.Dual ℤ (Fin 3 → ℤ) :=
  LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 1 -
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 2

theorem upperCoroot_upperWeight :
    upperCoroot GL2TimesGmSplitReductive.upperWeight = 2 := by
  show GL2TimesGmSplitReductive.upperWeight 1 - GL2TimesGmSplitReductive.upperWeight 2 = 2
  rfl

theorem mem_roots_iff (x : Fin 3 → ℤ) :
    x ∈ GL2TimesGmSplitReductive.roots ↔
      x = GL2TimesGmSplitReductive.upperWeight ∨ x = -GL2TimesGmSplitReductive.upperWeight := by
  rw [← GL2TimesGmSplitReductive.lowerWeight_eq_neg_upperWeight]
  simp [GL2TimesGmSplitReductive.roots]

variable (p : ℕ) (hp : p.Prime)

/-- **The strong split reductive datum of the exact `GL₂ × 𝔾ₘ` model over
`ℤ_(p)`.** -/
noncomputable def sga3Datum :
    SplitReductiveSGA3Datum.{0, 0}
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp).model where
  toSplitReductiveDatum :=
    GL2TimesGmSplitReductive.splitReductiveDatum (R := IntLocalizedAt p hp)
  smooth := standardToricTargetModel_isSmooth p hp
  reductiveGeometricFibres :=
    StandardModularTargetGeometricReductivity.exactTarget_hasIntrinsicReductiveGeometricFibres
      p hp
  rootDatum := rankOneRootDatum (S := GL2TimesGmSplitReductive.roots)
    mem_roots_iff upperCoroot_upperWeight
  rootDatum_pairing := rfl
  rootDatum_root := fun _ => rfl
  rootDatum_reduced := rankOneRootDatum_isReduced mem_roots_iff upperCoroot_upperWeight

/-- **The exact `GL₂ × 𝔾ₘ` model over `ℤ_(p)` is split reductive in the strong
(SGA 3-oriented) sense.** -/
theorem isSplitReductiveSGA3 :
    IsSplitReductiveSGA3.{0, 0}
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp).model :=
  ⟨sga3Datum p hp⟩

end GL2TimesGmSGA3

end VasiuICM
