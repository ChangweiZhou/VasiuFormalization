import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Flat

/-!
# Quotient by a directed union of ideals, each with a flat quotient

Over a Dedekind domain `R`: if `A` is an `R`-algebra and `I i` is a directed family of ideals of
`A`, each the kernel of a ring map `A → B i` with `B i` flat over `R`, then `A ⧸ ⨆ i, I i` is flat
over `R`. Used for the flatness of the closed piece `⋂ π_{K₂}⁻¹(V)` of a full model
(`Va3/ClopenInterSubscheme.lean`).
-/

namespace VasiuICM.FlatQuotientDirected

theorem flat_quotient_iSup {R A : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [CommRing A] (φ : R →+* A) {ι : Type*} [Nonempty ι] (I : ι → Ideal A)
    (hdir : Directed (· ≤ ·) I) (B : ι → Type*) [∀ i, CommRing (B i)] (ψ : ∀ i, A →+* B i)
    (hker : ∀ i, RingHom.ker (ψ i) = I i) (hflat : ∀ i, ((ψ i).comp φ).Flat) :
    ((Ideal.Quotient.mk (⨆ i, I i)).comp φ).Flat := by
  letI := ((Ideal.Quotient.mk (⨆ i, I i)).comp φ).toAlgebra
  change Module.Flat R (A ⧸ ⨆ i, I i)
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot]
  refine (Submodule.eq_bot_iff _).2 fun b hb => ?_
  obtain ⟨o, ho⟩ := hb
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h1 : φ o * a ∈ ⨆ i, I i := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact ho
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed I hdir).1 h1
  rw [← hker i, RingHom.mem_ker, map_mul] at hi
  letI := ((ψ i).comp φ).toAlgebra
  haveI : Module.Flat R (B i) := hflat i
  have ho0 : (o : R) ≠ 0 := nonZeroDivisors.coe_ne_zero o
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := B i) (IsRegular.of_ne_zero ho0)
  have h2 : ψ i a = 0 := by
    apply hreg
    change (o : R) • ψ i a = (o : R) • 0
    rw [smul_zero, Algebra.smul_def]
    exact hi
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_iSup_of_mem i) (by rw [← hker i]; exact h2)

end VasiuICM.FlatQuotientDirected
