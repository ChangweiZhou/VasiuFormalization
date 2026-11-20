import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdeles
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_IdeleClassVocab
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top.lean` (source SHA-256 `1a40c93326dde37b718832c115f4f97d9dcf23be90151c1d87f9511691400fab`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open scoped nonZeroDivisors
theorem NumberField.AdeleRing.principalIdeles_sup_unitIdelesOutside_eq_top
    (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    (hS : ∀ c : ClassGroup R, ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = c ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ∣ (I : Ideal R) → v ∈ S) :
    M4aHerbrand.principalIdeles R K ⊔ NumberField.AdeleRing.unitIdelesOutside R K S = ⊤ := by p2m_exact_reverting @_root_.P2MW.S_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top.solution
