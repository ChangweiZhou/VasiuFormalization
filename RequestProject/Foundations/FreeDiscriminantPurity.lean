import RequestProject.Reuse.PrimeHeightCompat
import RequestProject.Foundations.EtaleTraceForm
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Purity of the branch locus for finite free algebras (discriminant purity)

Let `A → B` be a finite free algebra with `A`-basis `b`, and `d = disc_{B/A}(b)` its
discriminant.  For a prime `𝔭 ⊆ A`:

* `d ∉ 𝔭` ⟹ `A → B` is étale at every prime `𝔮` of `B` over `𝔭`
  (`isEtaleAt_of_discr_notMem`);
* `d ∈ 𝔭` ⟹ some prime `𝔮` of `B` over `𝔭` is not étale
  (`exists_not_isEtaleAt_of_discr_mem`).

So the image of the branch locus in `Spec A` is exactly `V(d)`, a principal closed subset.
Combining with Krull's principal ideal theorem gives the **purity of the branch locus for
finite free covers** (`exists_height_one_branch_prime_of_basis`): over a Noetherian base,
if `A → B` is étale above the minimal primes of `A` and the branch locus is nonempty, then
it contains a prime whose contraction to `A` has height exactly one.

This is the "discriminant" half of Stacks 0BJH / 0BMA (the discriminant of a finite locally
free morphism cuts out the image of its ramification locus, Stacks 0BJF/0BVH); the field
case (étale ⟺ nondegenerate trace form, Stacks 0BIL) is
`VasiuICM.Foundations.etale_iff_traceForm_nondegenerate`, adapted from AxiomMath/Stacks
(Apache-2.0, commit f56a316dd).  The remaining input for the full Zariski–Nagata theorem is
freeness (flatness) of a finite normal algebra over a regular base, which needs the
Serre-criterion / Auslander–Buchsbaum machinery (see the report in `SOURCE_LEDGER.md`).
-/

namespace VasiuICM.Foundations

open TensorProduct

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (K : Type*) [CommRing K] [Algebra A K]

/-- Left multiplication by `1 ⊗ x` on `K ⊗[A] B` is the base change of left multiplication
by `x`. -/
theorem lmul_one_tmul_eq_baseChange (x : B) :
    Algebra.lmul K (K ⊗[A] B) (1 ⊗ₜ x) = (Algebra.lmul A B x).baseChange K := by
  ext y
  simp

/-- The trace is compatible with base change. -/
theorem trace_one_tmul [Module.Free A B] [Module.Finite A B] (x : B) :
    Algebra.trace K (K ⊗[A] B) (1 ⊗ₜ x) = algebraMap A K (Algebra.trace A B x) := by
  rw [Algebra.trace_apply, Algebra.trace_apply, lmul_one_tmul_eq_baseChange,
    LinearMap.trace_baseChange]

/-- The discriminant is compatible with base change. -/
theorem discr_baseChange {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) :
    Algebra.discr K (b.baseChange K) = algebraMap A K (Algebra.discr A b) := by
  have : Module.Free A B := Module.Free.of_basis b
  have : Module.Finite A B := Module.Finite.of_basis b
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Module.Basis.baseChange_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact trace_one_tmul K _

end BaseChange

section Field

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Over a field, a finite free algebra is étale iff its discriminant is nonzero. -/
theorem etale_iff_discr_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K B) :
    Algebra.Etale K B ↔ Algebra.discr K b ≠ 0 := by
  have : FiniteDimensional K B := Module.Finite.of_basis b
  rw [etale_iff_traceForm_nondegenerate, LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b]
  have : LinearMap.BilinForm.toMatrix b (Algebra.traceForm K B) = Algebra.traceMatrix K b := by
    ext i j
    rw [Algebra.traceForm_toMatrix, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [this, Algebra.discr_def]

end Field

section Fibre

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- If the fibre `κ(𝔭) ⊗ B` of a finite flat finitely presented algebra is étale, then
`A → B` is étale at every prime over `𝔭`. -/
theorem isEtaleAt_of_etale_fiber [Module.Finite A B] [Module.Flat A B]
    [Algebra.FinitePresentation A B] (p : Ideal A) [p.IsPrime]
    (hF : Algebra.Etale p.ResidueField (p.Fiber B))
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = p) :
    Algebra.IsEtaleAt A q := by
  set Ω := Ω[B⁄A]
  have hsub : Subsingleton (p.ResidueField ⊗[A] Ω) :=
    (KaehlerDifferential.tensorKaehlerEquivBase A p.ResidueField B (p.Fiber B)).subsingleton
  have : Module.Finite A Ω := Module.Finite.trans B Ω
  have hp : (⟨p, inferInstance⟩ : PrimeSpectrum A) ∉ Module.support A Ω := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr hsub
  rw [Module.notMem_support_iff'] at hp
  have hq' : (⟨q, inferInstance⟩ : PrimeSpectrum B) ∉ Module.support B Ω := by
    rw [Module.notMem_support_iff']
    intro m
    obtain ⟨r, hr, hrm⟩ := hp m
    refine ⟨algebraMap A B r, ?_, ?_⟩
    · intro h
      have h' : r ∈ q.comap (algebraMap A B) := h
      rw [hq] at h'
      exact hr h'
    · rw [algebraMap_smul]; exact hrm
  have : Algebra.IsUnramifiedAt A q := by
    have h := hq'
    rw [← Set.mem_compl_iff, ← Algebra.unramifiedLocus_eq_compl_support] at h
    exact h
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q

/-- If `A → B` is finite and étale at every prime over `𝔭`, the fibre `κ(𝔭) ⊗ B` is étale. -/
theorem etale_fiber_of_forall_isEtaleAt [Module.Finite A B] (p : Ideal A) [p.IsPrime]
    (h : ∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap A B) = p → Algebra.IsEtaleAt A q) :
    Algebra.Etale p.ResidueField (p.Fiber B) := by
  have hunr : Algebra.FormallyUnramified p.ResidueField (p.Fiber B) := by
    rw [← Algebra.unramifiedLocus_eq_univ_iff, Set.eq_univ_iff_forall]
    intro Q'
    let Q : Ideal B := Q'.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom
    have hQp : Q.comap (algebraMap A B) = p := by
      have h1 : Q.comap (algebraMap A B) =
          (Q'.asIdeal.comap (algebraMap p.ResidueField (p.Fiber B))).comap
            (algebraMap A p.ResidueField) := by
        rw [Ideal.comap_comap, Ideal.comap_comap]
        congr 1
        ext a
        simp [Algebra.algebraMap_eq_smul_one]
      have h2 : Q'.asIdeal.comap (algebraMap p.ResidueField (p.Fiber B)) = ⊥ :=
        Ideal.eq_bot_of_prime _
      rw [h1, h2, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
    have : Q.LiesOver p := ⟨by rw [Ideal.under, hQp]⟩
    have hEt : Algebra.IsEtaleAt A Q := h Q hQp
    have : Algebra.IsUnramifiedAt A Q := by
      unfold Algebra.IsEtaleAt at hEt
      unfold Algebra.IsUnramifiedAt
      infer_instance
    exact Algebra.IsUnramifiedAt.residueField p Q Q'.asIdeal rfl
  have : Algebra.FormallyEtale p.ResidueField (p.Fiber B) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
  have : Algebra.FinitePresentation p.ResidueField (p.Fiber B) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

end Fibre

section Discriminant

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)

/-- The fibre at `𝔭` of a finite free algebra is étale iff the discriminant is not in `𝔭`. -/
theorem etale_fiber_iff_discr_notMem (p : Ideal A) [p.IsPrime] :
    Algebra.Etale p.ResidueField (p.Fiber B) ↔ Algebra.discr A b ∉ p := by
  rw [etale_iff_discr_ne_zero (b.baseChange p.ResidueField), discr_baseChange, ne_eq,
    Ideal.algebraMap_residueField_eq_zero]

/-- **Discriminant criterion, unramified direction.** -/
theorem isEtaleAt_of_discr_notMem [Algebra.FinitePresentation A B] (q : Ideal B) [q.IsPrime]
    (hd : Algebra.discr A b ∉ q.comap (algebraMap A B)) : Algebra.IsEtaleAt A q := by
  have : Module.Free A B := Module.Free.of_basis b
  have : Module.Finite A B := Module.Finite.of_basis b
  exact isEtaleAt_of_etale_fiber _ ((etale_fiber_iff_discr_notMem b _).mpr hd) q rfl

/-- **Discriminant criterion, ramified direction.** If the discriminant lies in `𝔭`, some
prime over `𝔭` is not étale. -/
theorem exists_not_isEtaleAt_of_discr_mem (p : Ideal A) [p.IsPrime]
    (hd : Algebra.discr A b ∈ p) :
    ∃ (q : Ideal B) (_ : q.IsPrime), q.comap (algebraMap A B) = p ∧ ¬ Algebra.IsEtaleAt A q := by
  have : Module.Finite A B := Module.Finite.of_basis b
  by_contra hcon
  push_neg at hcon
  exact (etale_fiber_iff_discr_notMem b p).mp
    (etale_fiber_of_forall_isEtaleAt p fun q _ hq => hcon q inferInstance hq) hd

include b in
/-- **Purity of the branch locus for finite free algebras.**  Let `A` be Noetherian and
`A → B` a finite free algebra (basis `b`) which is étale at every prime lying over a minimal
prime of `A`.  If `A → B` is not étale at some prime, then it is not étale at some prime
whose contraction to `A` has height exactly one. -/
theorem exists_height_one_branch_prime_of_basis [IsNoetherianRing A]
    (hgen : ∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap A B) ∈ minimalPrimes A →
      Algebra.IsEtaleAt A q)
    (hbr : ∃ (q : Ideal B) (_ : q.IsPrime), ¬ Algebra.IsEtaleAt A q) :
    ∃ (q : Ideal B) (_ : q.IsPrime), ¬ Algebra.IsEtaleAt A q ∧
      (q.comap (algebraMap A B)).height = 1 := by
  have : Module.Finite A B := Module.Finite.of_basis b
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨q, hq, hne⟩ := hbr
  set d := Algebra.discr A b
  have hdq : d ∈ q.comap (algebraMap A B) := by
    by_contra h
    exact hne (isEtaleAt_of_discr_notMem b q h)
  obtain ⟨p₀, hp₀, -⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {d} ≤ q.comap (algebraMap A B) from
      (Ideal.span_singleton_le_iff_mem _).mpr hdq)
  have hp₀prime : p₀.IsPrime := hp₀.1.1
  have hdp₀ : d ∈ p₀ := (Ideal.span_singleton_le_iff_mem _).mp hp₀.1.2
  obtain ⟨q₀, hq₀, hq₀p, hq₀ne⟩ := exists_not_isEtaleAt_of_discr_mem b p₀ hdp₀
  refine ⟨q₀, hq₀, hq₀ne, ?_⟩
  rw [hq₀p]
  have hle : p₀.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {d}) p₀ hp₀
  have hne0 : p₀.height ≠ 0 := by
    intro h0
    have hmin : p₀ ∈ minimalPrimes A := Ideal.primeHeight_eq_zero_iff.mp (Ideal.height_eq_primeHeight p₀ ▸ h0)
    exact hq₀ne (hgen q₀ (hq₀p ▸ hmin))
  have : p₀.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp this
  rw [← hn] at hle hne0 ⊢
  have : n ≤ 1 := by exact_mod_cast hle
  have : n ≠ 0 := by rintro rfl; exact hne0 rfl
  have : n = 1 := by omega
  simp [this]

end Discriminant

end VasiuICM.Foundations
