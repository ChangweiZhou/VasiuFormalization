import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases

/-!
# Descent of flatness along a finite flat cover

The `n`-chart descent of this project reduces its flatness obligation to *chart
flatness*, and the routes available for that obligation so far were either
geometric (smoothness, local freeness) or global
(`Module.Flat.of_surjective_algebraMap`: flatness over the global base implies
flatness over a quotient chart base).  This file adds a genuinely local-to-
global route.

Mathlib knows that flatness descends along a *single* faithfully flat algebra
(`Module.Flat.of_flat_tensorProduct`).  A finite family of flat algebras which
is only *jointly* faithfully flat — a flat cover of `Spec R`, none of whose
members need be faithfully flat on its own — is enough:

* `Module.Flat.of_flat_tensorProduct_of_faithfullyFlat` — the tensor form of
  the descent, for a faithfully flat *module* `S` (no algebra structure
  required): if `S ⊗[R] M` is flat over `R`, then `M` is flat over `R`.  This
  generalizes Mathlib's algebra statement, which needs flatness of `S ⊗[R] M`
  over `S`;
* `Module.Flat.pi_of_fintype` — a finite product of flat modules is flat;
* `Module.FaithfullyFlat.pi_of_maximal_cover` — a finite family of flat
  `R`-algebras such that every maximal ideal of `R` stays proper in *some*
  member has faithfully flat product: the algebraic form of "the family covers
  `Spec R`";
* `Module.Flat.of_flat_cover` and `Module.flat_iff_flat_cover` — **descent of
  flatness along a finite flat cover**: `M` is flat over `R` if and only if
  every base change `S i ⊗[R] M` is flat over `S i`;
* `Module.FaithfullyFlat.of_faithfullyFlat_cover` and
  `Module.faithfullyFlat_iff_faithfullyFlat_cover` — the same for *faithful*
  flatness;
* `Module.FaithfullyFlat.pi_localizationAway_of_span_eq_top` and
  `Module.Flat.of_flat_localizationAway_cover` — the Zariski instance: a finite
  family of elements generating the unit ideal gives such a cover, so flatness
  may be checked on a finite principal open cover.  This exhibits the criterion
  as non-vacuous with members that are individually *not* faithfully flat (for
  instance `ℤ[1/2]` and `ℤ[1/3]` over `ℤ`, see
  `Module.Flat.of_flat_two_localizationAway`).
-/

namespace VasiuICM

universe u v w t

open TensorProduct

namespace Module

variable {R : Type u} [CommRing R]

/-- **Tensor form of faithfully flat descent of flatness.**  If `S` is a
faithfully flat `R`-module and `S ⊗[R] M` is flat over `R`, then `M` is flat
over `R`.  No algebra structure on `S` is needed; when `S` is an `R`-algebra
and `S ⊗[R] M` is `S`-flat, `Module.Flat.trans` supplies the hypothesis. -/
theorem Flat.of_flat_tensorProduct_of_faithfullyFlat (S : Type v) [AddCommGroup S] [Module R S]
    [Module.FaithfullyFlat R S] (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Flat R (S ⊗[R] M)] : Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
  have h : LinearMap.lTensor S (LinearMap.lTensor M f) =
      (TensorProduct.assoc R S M P).toLinearMap ∘ₗ LinearMap.lTensor (S ⊗[R] M) f ∘ₗ
        (TensorProduct.assoc R S M N).symm.toLinearMap := by
    ext; simp
  simpa [h] using! Module.Flat.lTensor_preserves_injective_linearMap (M := S ⊗[R] M) f hf

/-- A finite product of flat modules is flat. -/
theorem Flat.pi_of_fintype {ι : Type t} [Fintype ι] [DecidableEq ι] (N : ι → Type v)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module.Flat R (N i)] :
    Module.Flat R (∀ i, N i) :=
  Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι N).symm

variable {ι : Type t} [Fintype ι] [DecidableEq ι]
variable (S : ι → Type v) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]

/-- **A flat family that covers `Spec R` has faithfully flat product.**  If
every `S i` is flat over `R` and every maximal ideal `m` of `R` stays proper in
at least one member of the family, then `∀ i, S i` is faithfully flat over `R`.
No single member has to be faithfully flat. -/
theorem FaithfullyFlat.pi_of_maximal_cover [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤) :
    Module.FaithfullyFlat R (∀ i, S i) := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨Flat.pi_of_fintype S, ?_⟩
  intro I hI hsmul
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨i, hi⟩ := hcover m hm
  apply hi
  have hsurj : Function.Surjective (LinearMap.proj i : (∀ j, S j) →ₗ[R] S i) :=
    fun x => ⟨Function.update 0 i x, by simp⟩
  have h1 : Submodule.map (LinearMap.proj i : (∀ j, S j) →ₗ[R] S i) (I • ⊤) = I • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  rw [hsmul, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at h1
  have h2 : m • (⊤ : Submodule R (S i)) = ⊤ :=
    le_antisymm le_top (h1.le.trans (Submodule.smul_mono hIm le_rfl))
  rw [Ideal.smul_top_eq_map] at h2
  exact (Submodule.restrictScalars_eq_top_iff R (S i) (S i)).mp h2

variable (M : Type w) [AddCommGroup M] [Module R M]

/-- **Descent of flatness along a finite flat cover.**  Let `S i` be finitely
many flat `R`-algebras which jointly cover `Spec R`, in the sense that every
maximal ideal of `R` remains proper in some `S i`.  If every base change
`S i ⊗[R] M` is flat over `S i`, then `M` is flat over `R`.

For a one-member family this is Mathlib's faithfully flat descent; the point
here is that no member has to be faithfully flat on its own. -/
theorem Flat.of_flat_cover [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤)
    (hflat : ∀ i, Module.Flat (S i) (S i ⊗[R] M)) : Module.Flat R M := by
  haveI : Module.FaithfullyFlat R (∀ i, S i) := FaithfullyFlat.pi_of_maximal_cover S hcover
  haveI : ∀ i, Module.Flat R (S i ⊗[R] M) := by
    intro i
    letI := hflat i
    exact Module.Flat.trans R (S i) (S i ⊗[R] M)
  haveI : Module.Flat R (∀ i, S i ⊗[R] M) := Flat.pi_of_fintype _
  have e : (∀ i, S i) ⊗[R] M ≃ₗ[R] ∀ i, S i ⊗[R] M :=
    (TensorProduct.comm R _ M) ≪≫ₗ (TensorProduct.piRight R R M S) ≪≫ₗ
      (LinearEquiv.piCongrRight fun i => TensorProduct.comm R M (S i))
  haveI : Module.Flat R ((∀ i, S i) ⊗[R] M) := Module.Flat.of_linearEquiv e
  exact Flat.of_flat_tensorProduct_of_faithfullyFlat (∀ i, S i) M

/-- Base changing an ideal along an algebra keeps the "generates everything"
relation: if `m` generates `M` over `R`, then its image generates the base
change of `M`. -/
theorem map_smul_top_tensor {S : Type v} [CommRing S] [Algebra R S]
    (m : Ideal R) (hm : m • (⊤ : Submodule R M) = ⊤) :
    (Ideal.map (algebraMap R S) m) • (⊤ : Submodule S (S ⊗[R] M)) = ⊤ := by
  refine le_antisymm le_top fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | tmul s x =>
      have hx : x ∈ m • (⊤ : Submodule R M) := by rw [hm]; trivial
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y _
        have hEq : s ⊗ₜ[R] (a • y) = (algebraMap R S a) • (s ⊗ₜ[R] y) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
          simp
        rw [hEq]
        exact Submodule.smul_mem_smul (_root_.Ideal.mem_map_of_mem _ ha) Submodule.mem_top
      · intro y z hy hz
        rw [TensorProduct.tmul_add]
        exact add_mem hy hz

/-- **Descent of faithful flatness along a finite flat cover.**  If every base
change `S i ⊗[R] M` is faithfully flat over `S i`, then `M` is faithfully flat
over `R`. -/
theorem FaithfullyFlat.of_faithfullyFlat_cover [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤)
    (hff : ∀ i, Module.FaithfullyFlat (S i) (S i ⊗[R] M)) :
    Module.FaithfullyFlat R M := by
  have hflat : Module.Flat R M :=
    Flat.of_flat_cover S M hcover fun i => by haveI := hff i; infer_instance
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨hflat, ?_⟩
  intro I hI hsmul
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨i, hi⟩ := hcover m hm
  have hmtop : m • (⊤ : Submodule R M) = ⊤ :=
    le_antisymm le_top (hsmul.ge.trans (Submodule.smul_mono hIm le_rfl))
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal (S i) (S i ⊗[R] M)).mp
    (hff i)).2 (Ideal.map (algebraMap R (S i)) m) hi (map_smul_top_tensor (S := S i) M m hmtop)

/-- **Faithful flatness may be checked on a finite flat cover.** -/
theorem faithfullyFlat_iff_faithfullyFlat_cover [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤) :
    Module.FaithfullyFlat R M ↔ ∀ i, Module.FaithfullyFlat (S i) (S i ⊗[R] M) :=
  ⟨fun _ _ => inferInstance, FaithfullyFlat.of_faithfullyFlat_cover S M hcover⟩

/-- **Flatness may be checked on a finite flat cover.**  The converse direction
is stability of flatness under base change. -/
theorem flat_iff_flat_cover [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤) :
    Module.Flat R M ↔ ∀ i, Module.Flat (S i) (S i ⊗[R] M) :=
  ⟨fun _ i => Module.Flat.baseChange R (S i) M, Flat.of_flat_cover S M hcover⟩

end Module

namespace Module

variable {R : Type u} [CommRing R] {ι : Type t} [Fintype ι] [DecidableEq ι]

/-- A prime ideal missing `f` stays proper in the localization away from `f`. -/
theorem map_localizationAway_ne_top {f : R} {m : Ideal R} (hm : m.IsPrime) (hf : f ∉ m) :
    Ideal.map (algebraMap R (Localization.Away f)) m ≠ ⊤ := by
  have hd : Disjoint (Submonoid.powers f : Set R) (m : Set R) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hf (hm.mem_of_pow_mem n hx)
  exact (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f)
    (Localization.Away f) m hm hd).ne_top

/-- **A finite principal open cover is a flat cover.**  If `f : ι → R` generates
the unit ideal, then `∀ i, Localization.Away (f i)` is faithfully flat over
`R`. -/
theorem FaithfullyFlat.pi_localizationAway_of_span_eq_top (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Module.FaithfullyFlat R (∀ i, Localization.Away (f i)) := by
  refine FaithfullyFlat.pi_of_maximal_cover _ fun m hm => ?_
  have : ∃ i, f i ∉ m := by
    by_contra hcon
    push_neg at hcon
    exact hm.ne_top (top_le_iff.mp (hf ▸ Ideal.span_le.mpr (by
      rintro x ⟨i, rfl⟩; exact hcon i)))
  obtain ⟨i, hi⟩ := this
  exact ⟨i, map_localizationAway_ne_top hm.isPrime hi⟩

/-- **Zariski-local descent of flatness.**  For finitely many elements
generating the unit ideal, a module is flat as soon as each of its principal
localizations is flat over the corresponding localized base. -/
theorem Flat.of_flat_localizationAway_cover (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (M : Type w) [AddCommGroup M] [Module R M]
    (hflat : ∀ i, Module.Flat (Localization.Away (f i))
      (Localization.Away (f i) ⊗[R] M)) :
    Module.Flat R M := by
  refine Flat.of_flat_cover (fun i => Localization.Away (f i)) M (fun m hm => ?_) hflat
  have : ∃ i, f i ∉ m := by
    by_contra hcon
    push_neg at hcon
    exact hm.ne_top (top_le_iff.mp (hf ▸ Ideal.span_le.mpr (by
      rintro x ⟨i, rfl⟩; exact hcon i)))
  obtain ⟨i, hi⟩ := this
  exact ⟨i, map_localizationAway_ne_top hm.isPrime hi⟩

/-- **A two-member cover of `Spec R` by principal opens.**  If `f` and `g`
generate the unit ideal, flatness over `R` follows from flatness of the two
localized base changes; neither localization is faithfully flat over `R` in
general (`ℤ[1/2]` and `ℤ[1/3]` over `ℤ`). -/
theorem Flat.of_flat_two_localizationAway (f g : R) (hfg : Ideal.span ({f, g} : Set R) = ⊤)
    (M : Type w) [AddCommGroup M] [Module R M]
    (hf : Module.Flat (Localization.Away f) (Localization.Away f ⊗[R] M))
    (hg : Module.Flat (Localization.Away g) (Localization.Away g ⊗[R] M)) :
    Module.Flat R M := by
  refine Flat.of_flat_localizationAway_cover (ι := Fin 2) ![f, g] ?_ M ?_
  · rw [show Set.range ![f, g] = ({f, g} : Set R) by
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]]
    exact hfg
  · intro i
    fin_cases i
    · exact hf
    · exact hg

end Module

end VasiuICM
