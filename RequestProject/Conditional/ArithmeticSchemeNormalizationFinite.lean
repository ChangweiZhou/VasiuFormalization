import RequestProject.Concrete.ArithmeticNormalizationFinite
import RequestProject.Conditional.ICMBaseChangeNormalization

/-!
# The normalization morphism `ν` is finite in Vasiu's arithmetic situations

## The source clause

* **[Va3, proof of Prop. 3.4.1]** — "As `𝒮ᵢ` is an excellent scheme (it is of finite type over
  `O_(v)`), we get that `𝒫ᵢ` is finite over `𝒮ᵢ`"; quoted by
  **[GST, ST.tex §8.2.3]** as "The morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite".
* **[Va3, 6.1.2]** — `𝓜₁` is the normalization of the *smooth* (hence normal) model
  `𝓜_{O_(v₁)}` in the ring of fractions `𝓡` of `Sh_{H₁}(G₁,X₁)`.
* **[Va3, 3.2.13]**, **[GST, ST.tex §8.2]** — the arithmetic base changes along which this is
  transported.

`RequestProject/Conditional/SchemeNormalization.lean` (Scheme 1) constructs the actual
normalization `ν : 𝓝 ⟶ 𝓜` and proves it integral, isolating *finiteness* as the single source
clause `FiniteNormalizationTheorem`.  This file **proves** that clause in the arithmetic
situations, and is therefore the place where the boundary disappears from the Vasiu pathway.

## Structure of the argument

1. `nu_app_finite_of_moduleFinite` — the **chart bridge**: on an affine open `U` of the model,
   the ring map of `ν` is (up to Mathlib's canonical isomorphism) the structural map
   `Γ(𝓜,U) → integralClosure Γ(𝓜,U) Γ(𝒢, g⁻¹U)`, so module-finiteness of the affine
   normalization gives finiteness of `ν.app U`.
2. `isFinite_of_iSup_eq_top` — the **actual local-to-global passage**, using Mathlib's locality
   of `AlgebraicGeometry.IsFinite` (its affine property is `affineAnd RingHom.Finite`).  No
   second scheme-level boundary is left.
3. `finiteNormalizationTheorem_of_charts` — the two combined: an affine cover of the model on
   whose charts the affine normalization is module-finite proves `FiniteNormalizationTheorem`.
4. The arithmetic instantiations, via
   `RequestProject/Concrete/ArithmeticNormalizationFinite.lean`: a Dedekind/DVR base, the
   localization `O_(v)`, and algebras integral over them.
5. `FiniteNormalizationTheorem.baseChange` — finiteness transports along the smooth (in
   particular étale) arithmetic base changes of Scheme 5.
-/

namespace VasiuICM.ArithmeticSchemeNormalization

open AlgebraicGeometry CategoryTheory
open VasiuICM.SchemeNormalization VasiuICM.AffineNormalization VasiuICM.ArithmeticNormalization

universe u

/-! ## 1. Local-to-global: `IsFinite` from an affine cover of the target -/

/-- **The actual local-to-global passage for finiteness.**  If `f` is an affine morphism and the
target is covered by affine opens `U i` on each of which the induced ring map `f.app (U i)` is
module-finite, then `f` is an actual finite morphism of schemes.

This is Mathlib's locality of `AlgebraicGeometry.IsFinite` (whose affine property is
`affineAnd RingHom.Finite`), used to remove any scheme-level boundary between the affine
theorem and the global statement. -/
theorem isFinite_of_iSup_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {ι : Type*}
    (U : ι → Y.Opens) (hUaff : ∀ i, IsAffineOpen (U i)) (hU : ⨆ i, U i = ⊤)
    (hfin : ∀ i, (f.app (U i)).hom.Finite) : IsFinite f := by
  refine HasAffineProperty.of_iSup_eq_top (P := @IsFinite)
    (fun i ↦ ⟨U i, hUaff i⟩) hU fun i ↦ ?_
  haveI : IsAffine (f ⁻¹ᵁ U i) := IsAffineHom.isAffine_preimage (U i) (hUaff i)
  refine ⟨inferInstanceAs (IsAffine (f ⁻¹ᵁ U i).toScheme), ?_⟩
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.finite_respectsIso.cancel_right_isIso]
  change RingHom.Finite (Scheme.Hom.app f ((U i).ι ''ᵁ ⊤)).hom
  rw [Scheme.Opens.ι_image_top]
  exact hfin i

/-! ## 2. The chart bridge -/

variable {S : Scheme.{u}} (D : SchemeNormalizationData S)

/-- **The chart bridge.**  On an affine open `U` of the model, the map of sections of the actual
normalization morphism `ν` is, up to Mathlib's canonical identification of `Γ(𝓝, ν⁻¹U)` with the
affine normalization `integralClosure Γ(𝓜,U) Γ(𝒢, g⁻¹U)`, the structural inclusion.  Hence
module-finiteness of the affine normalization on the chart gives finiteness of the ring map
attached to `ν` on that chart. -/
theorem nu_app_finite_of_moduleFinite {U : D.model.Opens} (hU : IsAffineOpen U)
    (h : letI := (D.genericToModel.app U).hom.toAlgebra
      Module.Finite Γ(D.model, U)
        (ringNormalizationIn Γ(D.model, U) Γ(D.generic, D.genericToModel ⁻¹ᵁ U))) :
    (D.nu.app U).hom.Finite := by
  letI := (D.genericToModel.app U).hom.toAlgebra
  rw [show D.nu = D.genericToModel.fromNormalization from rfl,
    Scheme.Hom.fromNormalization_app D.genericToModel hU, CommRingCat.hom_comp,
    RingHom.finite_respectsIso.cancel_right_isIso]
  exact finite_algebraMap_ringNormalizationIn _ _ h

/-! ## 3. Finiteness of `ν` from the charts -/

/-- **Finiteness of the actual normalization morphism from module-finiteness on charts.**  If the
model is covered by affine opens on each of which the affine normalization
`integralClosure Γ(𝓜,U) Γ(𝒢, g⁻¹U)` is a finite module, then `ν : 𝓝 ⟶ 𝓜` is an actual finite
morphism of schemes: the clause of [Va3, proof of Prop. 3.4.1]. -/
theorem nu_isFinite_of_charts {ι : Type*} (U : ι → D.model.Opens)
    (hUaff : ∀ i, IsAffineOpen (U i)) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, letI := (D.genericToModel.app (U i)).hom.toAlgebra
      Module.Finite Γ(D.model, U i)
        (ringNormalizationIn Γ(D.model, U i) Γ(D.generic, D.genericToModel ⁻¹ᵁ (U i)))) :
    IsFinite D.nu :=
  isFinite_of_iSup_eq_top D.nu U hUaff hU fun i ↦
    nu_app_finite_of_moduleFinite D (hUaff i) (h i)

/-- **The source clause `FiniteNormalizationTheorem`, proved from the charts.**  This replaces
the boundary of `RequestProject/Conditional/SchemeNormalization.lean` by an actual theorem as
soon as the affine normalizations on an affine cover of the model are module-finite. -/
theorem finiteNormalizationTheorem_of_charts {ι : Type*} (U : ι → D.model.Opens)
    (hUaff : ∀ i, IsAffineOpen (U i)) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, letI := (D.genericToModel.app (U i)).hom.toAlgebra
      Module.Finite Γ(D.model, U i)
        (ringNormalizationIn Γ(D.model, U i) Γ(D.generic, D.genericToModel ⁻¹ᵁ (U i)))) :
    FiniteNormalizationTheorem D :=
  ⟨nu_isFinite_of_charts D U hUaff hU h⟩

/-! ## 4. The affine arithmetic theorems -/

section AffineArithmetic

/-- **Finiteness of `ν` for an affine model, from module-finiteness of the affine
normalization.**  The bridge between the ring-level theorems of
`RequestProject/Concrete/ArithmeticNormalizationFinite.lean` and the scheme-level clause. -/
theorem finiteNormalizationTheorem_of_moduleFinite (A L : Type u) [CommRing A] [CommRing L]
    [Algebra A L] (h : Module.Finite A (ringNormalizationIn A L)) :
    FiniteNormalizationTheorem (affineData A L) :=
  finiteNormalizationTheorem_affine A L (finite_algebraMap_ringNormalizationIn A L h)

/-- **Case A: an arithmetic Dedekind base.**  For a Dedekind domain `O` with fraction field `K`
of characteristic `0` and a finite extension `L` of `K`, the normalization morphism
`Spec (O^nor) ⟶ Spec O` is an actual finite morphism.  This is [Va3, 3.2.9] / [Va3, 6.2.3]:
"the normalization of `ℤ_{(p)}` in `E(G,X)`". -/
theorem finiteNormalizationTheorem_dedekind (O K L : Type u) [CommRing O] [IsDedekindDomain O]
    [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra O L] [IsScalarTower O K L] :
    FiniteNormalizationTheorem (affineData O L) :=
  finiteNormalizationTheorem_of_moduleFinite O L
    (moduleFinite_ringNormalizationIn_dedekind O K L)

/-- **Case A′: the localization `O_(v)`.**  Vasiu's arithmetic base is the localization of the
ring of integers `O_E` of a number field at a prime `v`; the finiteness of the normalization
morphism survives that localization. -/
theorem finiteNormalizationTheorem_localization (O K L Om : Type u) [CommRing O]
    [IsDedekindDomain O] (M : Submonoid O) (hM : M ≤ nonZeroDivisors O) [CommRing Om]
    [Algebra O Om] [IsLocalization M Om] [Field K] [CharZero K] [Algebra O K]
    [IsFractionRing O K] [Algebra Om K] [IsScalarTower O Om K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra Om L] [IsScalarTower Om K L] :
    FiniteNormalizationTheorem (affineData Om L) :=
  finiteNormalizationTheorem_of_moduleFinite Om L
    (moduleFinite_ringNormalizationIn_localization O K L Om M hM)

/-- **Case B: an affine chart which is integral (e.g. module-finite) over the arithmetic base.**
No normality is assumed on the chart ring `A`. -/
theorem finiteNormalizationTheorem_of_isIntegral_dedekind (O A K L : Type u) [CommRing O]
    [IsDedekindDomain O] [CommRing A] [Algebra O A] [Algebra.IsIntegral O A] [Field K]
    [CharZero K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra O L] [IsScalarTower O K L] [Algebra A L]
    [IsScalarTower O A L] :
    FiniteNormalizationTheorem (affineData A L) :=
  finiteNormalizationTheorem_of_moduleFinite A L
    (moduleFinite_ringNormalizationIn_of_isIntegral_dedekind O A K L)

/-- **Case C: a normal finite-type arithmetic chart.**  Any Noetherian integrally closed domain
`A` — in particular an affine chart of a *smooth* model over `O_(v)`, which is what
[Va3, 6.1.2] normalizes — has finite normalization in a finite separable extension of its
function field. -/
theorem finiteNormalizationTheorem_normal (A K L : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra A L]
    [IsScalarTower A K L] :
    FiniteNormalizationTheorem (affineData A L) :=
  finiteNormalizationTheorem_of_moduleFinite A L
    (moduleFinite_ringNormalizationIn_of_isIntegrallyClosed A K L)

/-- **The arithmetic base `O_(v)` of a number field, concretely.**  Let `E` be a number field,
`v` a prime of its ring of integers `O_E`, and `O_(v)` the localization of `O_E` at `v` —
exactly Vasiu's base ring.  For any finite extension `L` of `E`, the normalization morphism
`Spec (O_(v)^nor in L) ⟶ Spec O_(v)` is an actual finite morphism.

This is the situation of [Va3, 6.2.3] and of the passage `O_E → O_(v)` used throughout
[Va3, §3.2, §6.1–6.2]: the finiteness theorem survives that localization. -/
theorem finiteNormalizationTheorem_numberField_localization (E : Type u) [Field E]
    [NumberField E] (v : Ideal (NumberField.RingOfIntegers E)) [v.IsPrime] (Ov : Type u)
    [CommRing Ov] [Algebra (NumberField.RingOfIntegers E) Ov]
    [IsLocalization v.primeCompl Ov] [Algebra Ov E]
    [IsScalarTower (NumberField.RingOfIntegers E) Ov E] (L : Type u) [Field L] [Algebra E L]
    [FiniteDimensional E L] [Algebra Ov L] [IsScalarTower Ov E L] :
    FiniteNormalizationTheorem (affineData Ov L) :=
  finiteNormalizationTheorem_localization (NumberField.RingOfIntegers E) E L Ov v.primeCompl
    v.primeCompl_le_nonZeroDivisors

/-- **A finite-type arithmetic example.**  The relative affine line `O[X]` over an arithmetic
Dedekind base `O` (e.g. `O = O_(v)`) is a normal Noetherian finite-type arithmetic ring, so the
normalization of `Spec O[X]` in a finite extension `L` of its function field is finite over it.

This is a genuine *finite-type* case of the finiteness clause, of the kind occurring on the
charts of Vasiu's smooth models `𝓜_{O_(v)}`. -/
theorem finiteNormalizationTheorem_polynomial (O K L : Type u) [CommRing O] [IsDedekindDomain O]
    [Field K] [CharZero K] [Algebra (Polynomial O) K] [IsFractionRing (Polynomial O) K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra (Polynomial O) L]
    [IsScalarTower (Polynomial O) K L] :
    FiniteNormalizationTheorem (affineData (Polynomial O) L) :=
  finiteNormalizationTheorem_of_moduleFinite (Polynomial O) L
    (moduleFinite_ringNormalizationIn_polynomial O K L)

end AffineArithmetic

/-! ## 5. Base change -/

/-- **Finiteness transports along an arithmetic base change.**  If the normalization morphism
`ν` of a datum is finite, then so is the `ν` of the base changed datum along a *smooth* (in
particular étale) arithmetic base change — the case in which normalization commutes with base
change ([Va3, 3.2.13], [GST, ST.tex §8.2]).  The proof consumes the comparison isomorphism of
`RequestProject/Conditional/ICMBaseChangeNormalization.lean` (Scheme 5) together with Mathlib's
stability of `IsFinite` under base change; nothing is postulated. -/
theorem finiteNormalizationTheorem_baseChange {O O' : Type u} [CommRing O] [CommRing O']
    (B : VasiuICM.ICMBaseChange.ArithmeticBaseMap O O')
    (D : SchemeNormalizationData (VasiuICM.ICMGeometry.baseScheme O))
    (hB : Smooth B.baseMap) (hD : FiniteNormalizationTheorem D) :
    FiniteNormalizationTheorem (VasiuICM.ICMBaseChange.baseChangeNormalizationData B D) := by
  haveI := hD.nu_isFinite
  haveI : IsFinite (Limits.pullback.snd D.nu
      (VasiuICM.ICMBaseChange.baseChangeProj B D.modelToBase)) := inferInstance
  haveI : IsFinite (VasiuICM.ICMBaseChange.baseChangeMap B D.nu
      (rfl : D.nu ≫ D.modelToBase = D.structureMorphism)) := by
    rw [← VasiuICM.ICMBaseChange.normalizationBaseChangeIso_hom_snd B D]
    infer_instance
  haveI := VasiuICM.ICMBaseChange.isIso_normalizationBaseChangeComparison B D hB
  refine ⟨?_⟩
  rw [← VasiuICM.ICMBaseChange.normalizationBaseChangeComparison_nu B D]
  infer_instance

end VasiuICM.ArithmeticSchemeNormalization
