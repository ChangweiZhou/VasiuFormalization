import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_GenuineDescent
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit.lean` (source SHA-256 `8f2df469ff83a8904979722be87940729de8fd0550b0e6af3cfffa73b8555e19`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
attribute [-instance] instHenselianLocalRingOfCompactSpaceOfIsNoetherianRing NumberField.instHenselianLocalRingAdicCompletionIntegers instIsAdicCompleteMaximalIdealOfCompactSpace NumberField.instIsAdicCompleteMaximalIdealAdicCompletionIntegers instFiniteResidueFieldAdicCompletionRingOfIntegersWithZeroMultiplicativeInt_definitions NumberField.instCompactSpaceAdicCompletionIntegers Rat.adicCompletion.locallyCompactSpace NumberField.instFiniteResidueFieldAdicCompletionIntegers instWeaklyLocallyCompactSpaceAdicCompletionRingOfIntegers_definitions instLocallyCompactSpaceAdicCompletionRingOfIntegers_definitions instCountableOfNumberField_definitions

set_option autoImplicit false
open NumberField IsDedekindDomain

theorem HeckeCharacter.fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit (A B : Type*)
    [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (v : (AdeleRing (𝓞 B) B)ˣ) :
    HeckeCharacter.fadContentHom A (HeckeCharacter.projFin A
        ((M4aHerbrand.GenuineDescent.genuineBaseChange A B).idelicNorm v)) =
      HeckeCharacter.fracRelNormUnit A B
        (HeckeCharacter.fadContentHom B (HeckeCharacter.projFin B v)) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit.solution
