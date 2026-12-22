import Mathlib

/-!
# Flatness for a two-ideal (Milnor) patching square

Let `R` be a commutative ring and let `I`, `J` be two ideals with `I ⊓ J = ⊥`.
The square

```
R        →  R ⧸ I
↓            ↓
R ⧸ J    →  R ⧸ (I + J)
```

is the two-chart Milnor square attached to the closed cover
`Spec R = V(I) ∪ V(J)` (the cover is exhaustive precisely because `I ⊓ J = ⊥`).

This file proves the *localization half* of Milnor patching for flat modules:
away from the overlap `V(I + J)` the flatness of an `R`-module `M` is exactly
the flatness of its two chart base changes.

## Main results

* `Module.Flat.of_quotient_flat_localizedModule` — unconditional: if
  `(R ⧸ I) ⊗[R] M` is flat over `R ⧸ I` and `S` is a multiplicative set
  containing an annihilator of `I` (e.g. `S = P.primeCompl` for a prime `P`
  not containing `J`, when `I ⊓ J = ⊥`), then `LocalizedModule S M` is
  `R`-flat.

* `Module.Flat.of_inf_eq_bot_of_quotient_flat` — the reduction theorem: with
  `I ⊓ J = ⊥`, if both chart base changes are flat over their own quotient
  bases and `M` is flat locally at every maximal ideal containing `I + J`,
  then `M` is flat over `R`.

* `Module.flat_iff_quotient_flat_and_overlap` — the resulting characterization:
  flatness of `M` over `R` is equivalent to the conjunction of the two chart
  flatness statements and flatness at the maximal ideals of the overlap.

Nothing here is specific to the AE.3 setting; the statements are general
commutative algebra.
-/

open TensorProduct

set_option maxHeartbeats 1000000

universe u v

namespace TwoIdealFlatPatching

variable {R : Type u} [CommRing R]

/-- If every element of the ideal `I` is annihilated by some element of the
multiplicative set `S`, then the localization `T` of `R` at `S` is canonically
an `R ⧸ I`-algebra. -/
noncomputable def quotientLocalizationMap (I : Ideal R) (S : Submonoid R) (T : Type v)
    [CommRing T] [Algebra R T] [IsLocalization S T]
    (hI : ∀ i ∈ I, ∃ s ∈ S, s * i = 0) : R ⧸ I →+* T :=
  Ideal.Quotient.lift I (algebraMap R T) (by
    intro i hi
    obtain ⟨s, hs, hsi⟩ := hI i hi
    have hu : IsUnit (algebraMap R T s) := IsLocalization.map_units T ⟨s, hs⟩
    have h0 : algebraMap R T s * algebraMap R T i = 0 := by
      rw [← map_mul, hsi, map_zero]
    exact (hu.mul_right_eq_zero).mp h0)

@[simp]
theorem quotientLocalizationMap_mk (I : Ideal R) (S : Submonoid R) (T : Type v)
    [CommRing T] [Algebra R T] [IsLocalization S T]
    (hI : ∀ i ∈ I, ∃ s ∈ S, s * i = 0) (r : R) :
    quotientLocalizationMap I S T hI (Ideal.Quotient.mk I r) = algebraMap R T r := rfl

end TwoIdealFlatPatching

namespace Module.Flat

open TwoIdealFlatPatching

variable {R : Type u} [CommRing R]

/-- **Chart flatness localizes.**  If the base change of `M` to `R ⧸ I` is flat
over `R ⧸ I`, and every element of `I` is annihilated by an element of the
multiplicative set `S`, then the localization of `M` at `S` is `R`-flat. -/
theorem of_quotient_flat_localizedModule
    (I : Ideal R) (S : Submonoid R) (hI : ∀ i ∈ I, ∃ s ∈ S, s * i = 0)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hflat : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M)) :
    Module.Flat R (LocalizedModule S M) := by
  classical
  set T := Localization S with hT
  letI : Algebra (R ⧸ I) T := (quotientLocalizationMap I S T hI).toAlgebra
  haveI : IsScalarTower R (R ⧸ I) T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization (S.map (Ideal.Quotient.mk I)) T := by
    constructor
    constructor
    · rintro ⟨y, s, hs, rfl⟩
      have hy : algebraMap (R ⧸ I) T (Ideal.Quotient.mk I s) = algebraMap R T s := rfl
      rw [hy]
      exact IsLocalization.map_units T ⟨s, hs⟩
    · intro z
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S z
      exact ⟨⟨Ideal.Quotient.mk I r, ⟨Ideal.Quotient.mk I s, ⟨s, s.2, rfl⟩⟩⟩, hrs⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hab : algebraMap R T a = algebraMap R T b := hxy
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := S) (S := T) hab
      refine ⟨⟨Ideal.Quotient.mk I c, ⟨c, c.2, rfl⟩⟩, ?_⟩
      simpa using! congrArg (Ideal.Quotient.mk I) hc
  haveI : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M) := hflat
  haveI : Module.Flat T (T ⊗[R ⧸ I] ((R ⧸ I) ⊗[R] M)) := inferInstance
  have h1 : Module.Flat T (T ⊗[R] M) :=
    Module.Flat.of_linearEquiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) T T M).symm
  have h2 : Module.Flat R (T ⊗[R] M) :=
    (Module.flat_iff_of_isLocalization T S (T ⊗[R] M)).mp h1
  exact Module.Flat.of_linearEquiv
    ((IsLocalizedModule.isBaseChange S T (LocalizedModule.mkLinearMap S M)).equiv.restrictScalars R).symm

/-- Away from the overlap, chart flatness gives local flatness: if
`I ⊓ J = ⊥`, the prime `P` does not contain `J`, and the base change of `M`
to `R ⧸ I` is flat, then `M` is flat at `P`. -/
theorem of_inf_eq_bot_localizedModule
    {I J : Ideal R} (hIJ : I ⊓ J = ⊥) {P : Ideal R} [P.IsPrime] (hP : ¬ J ≤ P)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hflat : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M)) :
    Module.Flat R (LocalizedModule P.primeCompl M) := by
  obtain ⟨j, hjJ, hjP⟩ := Set.not_subset.mp hP
  refine of_quotient_flat_localizedModule I _ (fun i hi => ⟨j, hjP, ?_⟩) M hflat
  have hmem : j * i ∈ I ⊓ J := ⟨I.mul_mem_left _ hi, J.mul_mem_right _ hjJ⟩
  rw [hIJ] at hmem
  simpa using! hmem

/-- **Reduction of flatness to the overlap.**  Let `I ⊓ J = ⊥`, so that
`Spec R = V(I) ∪ V(J)`.  If the two chart base changes of `M` are flat over
their own quotient bases, and `M` is flat locally at every maximal ideal
containing `I + J`, then `M` is flat over `R`. -/
theorem of_inf_eq_bot_of_quotient_flat
    {I J : Ideal R} (hIJ : I ⊓ J = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hI : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M))
    (hJ : Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M))
    (hoverlap : ∀ (P : Ideal R) [P.IsMaximal], I ⊔ J ≤ P →
      Module.Flat R (LocalizedModule P.primeCompl M)) :
    Module.Flat R M := by
  refine Module.flat_of_localized_maximal M (fun P _ => ?_)
  by_cases hsup : I ⊔ J ≤ P
  · exact hoverlap P hsup
  · have hor : ¬ I ≤ P ∨ ¬ J ≤ P := by
      by_contra hc
      push_neg at hc
      exact hsup (sup_le hc.1 hc.2)
    rcases hor with hI' | hJ'
    · exact of_inf_eq_bot_localizedModule (I := J) (J := I) (by rwa [inf_comm]) hI' M hJ
    · exact of_inf_eq_bot_localizedModule (I := I) (J := J) hIJ hJ' M hI

/-- **The chart Tor obstruction vanishes.**  If `I ⊓ J = ⊥` and the base
change of `M` to `R ⧸ J` is flat over `R ⧸ J`, then `I ⊗[R] M → M` is
injective, i.e. `Tor₁ᴿ(R ⧸ I, M) = 0`.

The point is that `I · J = ⊥` makes `I` a module over `R ⧸ J` on which the
inclusion `I → R ⧸ J` is injective, and `I ⊗[R] M ≃ I ⊗[R ⧸ J] ((R ⧸ J) ⊗[R] M)`;
flatness of the right-hand chart then gives the injectivity. -/
theorem ideal_rTensor_injective_of_quotient_flat
    {I J : Ideal R} (hIJ : I ⊓ J = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hJ : Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M)) :
    Function.Injective (LinearMap.rTensor M (Submodule.subtype I)) := by
  haveI tors : Module.IsTorsionBySet R I (J : Set R) := by
    intro x a
    ext
    have hmem : (a : R) * (x : R) ∈ I ⊓ J := ⟨I.mul_mem_left _ x.2, J.mul_mem_right _ a.2⟩
    rw [hIJ] at hmem
    simpa [Submodule.coe_smul, smul_eq_mul] using! hmem
  letI : Module (R ⧸ J) I := tors.module
  haveI : IsScalarTower R (R ⧸ J) I := Module.IsTorsionBySet.isScalarTower tors
  haveI := hJ
  let iota : I →ₗ[R ⧸ J] (R ⧸ J) :=
    { toFun := fun x => Ideal.Quotient.mk J (x : R)
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        show Ideal.Quotient.mk J ((c • x : I) : R) = _
        rw [show ((c • x : I) : R) = c * (x : R) from rfl, map_mul]
        rfl }
  have hiota : Function.Injective iota := by
    intro x y hxy
    have hxy' : Ideal.Quotient.mk J (x : R) = Ideal.Quotient.mk J (y : R) := hxy
    have hJmem : (x : R) - (y : R) ∈ J := Ideal.Quotient.eq.mp hxy'
    have hb : ((x : R) - (y : R)) ∈ I ⊓ J := ⟨I.sub_mem x.2 y.2, hJmem⟩
    rw [hIJ] at hb
    exact Subtype.ext (sub_eq_zero.mp (by simpa using! hb))
  set N := (R ⧸ J) ⊗[R] M with hNdef
  let e : I ⊗[R ⧸ J] N ≃ₗ[R ⧸ J] I ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ J) (R ⧸ J) I M
  let psi : I ⊗[R] M →ₗ[R ⧸ J] N :=
    (TensorProduct.lid (R ⧸ J) N).toLinearMap ∘ₗ
      (LinearMap.rTensor N iota) ∘ₗ e.symm.toLinearMap
  have hpsiinj : Function.Injective psi := by
    have h1 : Function.Injective (LinearMap.rTensor N iota) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ hiota
    exact ((TensorProduct.lid (R ⧸ J) N).injective.comp h1).comp e.symm.injective
  have hcomp : ∀ z : I ⊗[R] M,
      LinearMap.rTensor M (Algebra.linearMap R (R ⧸ J))
        (LinearMap.rTensor M (Submodule.subtype I) z) = psi z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m =>
        have he : e.symm (x ⊗ₜ[R] m) = x ⊗ₜ[R ⧸ J] ((1 : R ⧸ J) ⊗ₜ[R] m) := by
          apply e.injective
          rw [e.apply_symm_apply]
          rw [show e (x ⊗ₜ[R ⧸ J] ((1 : R ⧸ J) ⊗ₜ[R] m)) =
            ((1 : R ⧸ J) • x) ⊗ₜ[R] m from
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R (R ⧸ J) (R ⧸ J) x m 1,
            one_smul]
        simp only [psi, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, he,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.rTensor_tmul,
          Submodule.subtype_apply, Algebra.linearMap_apply]
        rw [TensorProduct.smul_tmul']
        simp [iota]
    | add a b ha hb => simp only [map_add, ha, hb]
  intro a b hab
  apply hpsiinj
  rw [← hcomp, ← hcomp, hab]

/-- **Ideals of a quotient stay flat-tested.**  If the base change of `M` to
`R ⧸ I` is flat over `R ⧸ I`, then for every ideal `S` of `R ⧸ I` the map
`S ⊗[R] M → (R ⧸ I) ⊗[R] M` is injective. -/
theorem rTensor_quotientIdeal_subtype_injective (I : Ideal R) (S : Ideal (R ⧸ I))
    (M : Type u) [AddCommGroup M] [Module R M]
    (hI : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M)) :
    Function.Injective (LinearMap.rTensor M ((Submodule.subtype S).restrictScalars R)) := by
  classical
  haveI := hI
  set N := (R ⧸ I) ⊗[R] M with hN
  let e : ↥S ⊗[R ⧸ I] N ≃ₗ[R ⧸ I] ↥S ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ I) ↥S M
  let e2 : (R ⧸ I) ⊗[R ⧸ I] N ≃ₗ[R ⧸ I] (R ⧸ I) ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ I) (R ⧸ I) M
  have hsq : ∀ z : ↥S ⊗[R ⧸ I] N,
      LinearMap.rTensor M ((Submodule.subtype S).restrictScalars R) (e z)
        = e2 (LinearMap.rTensor N (Submodule.subtype S) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s n =>
        induction n using TensorProduct.induction_on with
        | zero => simp
        | tmul c m =>
            rw [show e (s ⊗ₜ[R ⧸ I] (c ⊗ₜ[R] m)) = (c • s) ⊗ₜ[R] m from
                  TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R (R ⧸ I) (R ⧸ I) s m c]
            simp only [LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars,
              Submodule.subtype_apply]
            rw [show e2 ((s : R ⧸ I) ⊗ₜ[R ⧸ I] (c ⊗ₜ[R] m)) = (c • (s : R ⧸ I)) ⊗ₜ[R] m from
                  TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R (R ⧸ I) (R ⧸ I)
                    (s : R ⧸ I) m c]
            rfl
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : Function.Injective (LinearMap.rTensor N (Submodule.subtype S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  intro x y hxy
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  rw [hsq, hsq] at hxy
  exact congrArg e (hinj (e2.injective hxy))

/-- The zero ideal always tests flat. -/
theorem rTensor_bot_subtype_injective (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.rTensor M (Submodule.subtype (⊥ : Ideal R))) := by
  intro x y _
  have hsub : ∀ z : (⊥ : Ideal R) ⊗[R] M, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m =>
        have hs : s = 0 := Subtype.ext ((Submodule.mem_bot R).mp s.2)
        simp [hs]
    | add a b ha hb => simp [ha, hb]
  rw [hsub x, hsub y]

/-- **The chart descent step for the ideal criterion.**  Suppose the base change
of `M` to `R ⧸ I` is flat over `R ⧸ I`.  Then for every ideal `a`, testing
flatness of `M` against `a` reduces to testing it against `a ⊓ I`.

This is the engine of Milnor patching for flat modules: the exact sequence
`0 → a ⊓ I → a → a·(R ⧸ I) → 0` shows that the kernel of `a ⊗ M → M` already
lives in the image of `(a ⊓ I) ⊗ M`, because the chart base change of `M` is
flat over the chart base. -/
theorem rTensor_subtype_injective_of_inf_of_quotient_flat (I a : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hI : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M))
    (hinf : Function.Injective (LinearMap.rTensor M (Submodule.subtype (a ⊓ I)))) :
    Function.Injective (LinearMap.rTensor M (Submodule.subtype a)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  set S : Ideal (R ⧸ I) := a.map (Ideal.Quotient.mk I) with hS
  let p : ↥a →ₗ[R] ↥S :=
    { toFun := fun x => ⟨Ideal.Quotient.mk I (x : R), Ideal.mem_map_of_mem _ x.2⟩
      map_add' := by intro x y; apply Subtype.ext; simp
      map_smul' := by
        intro r x
        apply Subtype.ext
        show Ideal.Quotient.mk I ((r • x : ↥a) : R) = _
        simp [Algebra.smul_def] }
  have hpsurj : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let j : ↥(a ⊓ I) →ₗ[R] ↥a := Submodule.inclusion inf_le_left
  have hexact : Function.Exact j p := by
    intro y
    constructor
    · intro hy
      have hmem : (y : R) ∈ I := by
        have hval := congrArg Subtype.val hy
        simpa [p, Ideal.Quotient.eq_zero_iff_mem] using! hval
      exact ⟨⟨(y : R), ⟨y.2, hmem⟩⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      show Ideal.Quotient.mk I ((w : R)) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr w.2.2
  have hcomp : ((Submodule.subtype S).restrictScalars R) ∘ₗ p
      = (Algebra.linearMap R (R ⧸ I)) ∘ₗ (Submodule.subtype a) := by
    ext x; rfl
  have hz2 : LinearMap.rTensor M p z = 0 := by
    apply (injective_iff_map_eq_zero _).mp (rTensor_quotientIdeal_subtype_injective I S M hI)
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, LinearMap.rTensor_comp,
      LinearMap.comp_apply, hz, map_zero]
  obtain ⟨w, rfl⟩ := (_root_.rTensor_exact M hexact hpsurj z).mp hz2
  have hw : LinearMap.rTensor M (Submodule.subtype (a ⊓ I)) w = 0 := by
    have hj : (Submodule.subtype a) ∘ₗ j = Submodule.subtype (a ⊓ I) := by ext x; rfl
    rw [← hj, LinearMap.rTensor_comp, LinearMap.comp_apply, hz]
  rw [(injective_iff_map_eq_zero _).mp hinf w hw, map_zero]

/-- **Milnor patching for flat modules, two charts.**  If `I ⊓ J = ⊥` — i.e.
`Spec R = V(I) ∪ V(J)` is an exhaustive closed cover — and both chart base
changes of `M` are flat over their own quotient bases, then `M` is flat over
`R`.  No hypothesis at the overlap `V(I + J)` is needed. -/
theorem of_inf_eq_bot_of_chart_flat {I J : Ideal R} (hIJ : I ⊓ J = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hI : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M))
    (hJ : Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro a
  refine rTensor_subtype_injective_of_inf_of_quotient_flat I a M hI ?_
  refine rTensor_subtype_injective_of_inf_of_quotient_flat J _ M hJ ?_
  have hbot : (a ⊓ I) ⊓ J = ⊥ :=
    le_antisymm (le_trans (inf_le_inf_right J (inf_le_right : a ⊓ I ≤ I)) hIJ.le) bot_le
  rw [hbot]
  exact rTensor_bot_subtype_injective M

/-- **Milnor patching for flat modules, finitely many charts.**  If the ideals
`I i`, `i ∈ s`, satisfy `⨅ i ∈ s, I i = ⊥` and every chart base change of `M`
is flat over its own quotient base, then `M` is flat over `R`. -/
theorem of_finset_iInf_eq_bot_of_chart_flat {ι : Type*} (s : Finset ι) (I : ι → Ideal R)
    (hbot : (⨅ i ∈ s, I i) = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hchart : ∀ i ∈ s, Module.Flat (R ⧸ I i) ((R ⧸ I i) ⊗[R] M)) :
    Module.Flat R M := by
  classical
  have key : ∀ (t : Finset ι), (∀ i ∈ t, Module.Flat (R ⧸ I i) ((R ⧸ I i) ⊗[R] M)) →
      ∀ a : Ideal R,
        Function.Injective (LinearMap.rTensor M (Submodule.subtype (a ⊓ ⨅ i ∈ t, I i))) →
          Function.Injective (LinearMap.rTensor M (Submodule.subtype a)) := by
    intro t
    induction t using Finset.induction with
    | empty =>
        intro _ a ha
        have htop : (⨅ i ∈ (∅ : Finset ι), I i) = ⊤ := by simp
        rw [htop, inf_top_eq] at ha
        exact ha
    | insert b u hb ih =>
        intro hflat a ha
        refine rTensor_subtype_injective_of_inf_of_quotient_flat (I b) a M
          (hflat b (Finset.mem_insert_self b u)) ?_
        refine ih (fun i hi => hflat i (Finset.mem_insert_of_mem hi)) (a ⊓ I b) ?_
        have hrw : (a ⊓ I b) ⊓ (⨅ i ∈ u, I i) = a ⊓ ⨅ i ∈ insert b u, I i := by
          rw [Finset.iInf_insert, inf_assoc]
        rw [hrw]
        exact ha
  rw [Module.Flat.iff_rTensor_injective']
  intro a
  refine key s hchart a ?_
  rw [hbot, inf_bot_eq]
  exact rTensor_bot_subtype_injective M

/-- The pairwise splitting of a family of ideals: intersecting the ideals of
all other indices with `I i` gives the total intersection. -/
theorem _root_.Ideal.iInf_compl_inf_le {ι : Type*} (I : ι → Ideal R) (i : ι) :
    (⨅ j ∈ ({i}ᶜ : Set ι), I j) ⊓ I i ≤ ⨅ j, I j := by
  refine le_iInf fun j => ?_
  rintro x ⟨hx1, hx2⟩
  by_cases hj : j = i
  · subst hj; exact hx2
  · have h1 := (Submodule.mem_iInf
      (fun k => ⨅ (_ : k ∈ ({i}ᶜ : Set ι)), I k)).mp hx1 j
    exact (Submodule.mem_iInf (fun (_ : j ∈ ({i}ᶜ : Set ι)) => I j)).mp h1 hj

/-- **Reduction of flatness to the multi-overlap, for an arbitrary closed
cover.**  Let `(I i)` be a family of ideals with `⨅ i, I i = ⊥`, so the closed
sets `V(I i)` cover `Spec R`.  If every chart base change `(R ⧸ I i) ⊗[R] M` is
flat over `R ⧸ I i`, and `M` is flat locally at every maximal ideal lying in
*all* the charts in the strong sense that it contains `⨅ j ≠ i, I j` for every
`i`, then `M` is flat over `R`. -/
theorem of_iInf_eq_bot_of_quotient_flat {ι : Type*} (I : ι → Ideal R)
    (hbot : ⨅ i, I i = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hchart : ∀ i, Module.Flat (R ⧸ I i) ((R ⧸ I i) ⊗[R] M))
    (hoverlap : ∀ (P : Ideal R) [P.IsMaximal],
      (∀ i, (⨅ j ∈ ({i}ᶜ : Set ι), I j) ≤ P) →
        Module.Flat R (LocalizedModule P.primeCompl M)) :
    Module.Flat R M := by
  refine Module.flat_of_localized_maximal M (fun P _ => ?_)
  by_cases hall : ∀ i, (⨅ j ∈ ({i}ᶜ : Set ι), I j) ≤ P
  · exact hoverlap P hall
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨x, hx, hxP⟩ := Set.not_subset.mp hi
    refine of_quotient_flat_localizedModule (I i) _ (fun a ha => ⟨x, hxP, ?_⟩) M
      (hchart i)
    have hmem : x * a ∈ ⨅ j, I j :=
      Ideal.iInf_compl_inf_le I i ⟨Ideal.mul_mem_right _ _ hx, (I i).mul_mem_left _ ha⟩
    rw [hbot] at hmem
    simpa using! hmem

end Module.Flat

namespace Module

variable {R : Type u} [CommRing R]

/-- **Two-ideal flatness criterion.**  For `I ⊓ J = ⊥`, an `R`-module `M` is
flat if and only if both chart base changes are flat over their quotient bases
and `M` is flat at every maximal ideal of the overlap `V(I + J)`. -/
theorem flat_iff_quotient_flat_and_overlap
    {I J : Ideal R} (hIJ : I ⊓ J = ⊥) (M : Type u) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      (Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M) ∧
        Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M) ∧
        ∀ (P : Ideal R) [P.IsMaximal], I ⊔ J ≤ P →
          Module.Flat R (LocalizedModule P.primeCompl M)) := by
  constructor
  · intro hM
    refine ⟨inferInstance, inferInstance, fun P _ _ => ?_⟩
    haveI : Module.Flat R (Localization P.primeCompl) :=
      IsLocalization.flat _ P.primeCompl
    haveI : Module.Flat (Localization P.primeCompl)
        (Localization P.primeCompl ⊗[R] M) := inferInstance
    have h : Module.Flat R (Localization P.primeCompl ⊗[R] M) :=
      Module.Flat.trans R (Localization P.primeCompl) _
    exact Module.Flat.of_linearEquiv
      ((IsLocalizedModule.isBaseChange P.primeCompl (Localization P.primeCompl)
        (LocalizedModule.mkLinearMap P.primeCompl M)).equiv.restrictScalars R).symm
  · rintro ⟨hI, hJ, hov⟩
    exact Module.Flat.of_inf_eq_bot_of_quotient_flat hIJ M hI hJ hov

/-- **Milnor patching for flat modules, as a characterization.**  For
`I ⊓ J = ⊥`, an `R`-module is flat exactly when both of its chart base changes
are flat over their own quotient bases.  This strengthens
`Module.flat_iff_quotient_flat_and_overlap`: the overlap condition is
automatic. -/
theorem flat_iff_chart_flat {I J : Ideal R} (hIJ : I ⊓ J = ⊥)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      (Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M) ∧
        Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M)) := by
  refine ⟨fun hM => ⟨inferInstance, inferInstance⟩, fun h => ?_⟩
  exact Module.Flat.of_inf_eq_bot_of_chart_flat hIJ M h.1 h.2

end Module
