import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NarrowRayClassGroup
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aKummer_normClassIndex_dvd_mul_of_tower

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aKummer_normClassIndex_dvd_mul_of_tower.lean` (source SHA-256 `b1eb53aa58c88bd59550ad98b4ec81348e17b01bf7730ed2b59f0244133de74d`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply

theorem M4aKummer.normClassIndex_dvd_mul_of_tower
    (k M E : Type*) [Field k] [NumberField k] [Field M] [NumberField M] [Field E] [NumberField E]
    [Algebra k M] [Algebra M E] [Algebra k E] [IsScalarTower k M E] (𝔣 : Ideal (𝓞 k)) :
    ((narrowRaySubgroup k 𝔣).subgroupOf (coprimeToModulus k 𝔣) ⊔
      ((coprimeToModulus E (𝔣.map (algebraMap (𝓞 k) (𝓞 E)))).map
        (raySymbolUnitsHom E (fun w : HeightOneSpectrum (𝓞 E) =>
          primeUnit k (w.under (𝓞 k)) ^ ((w.under (𝓞 k)).asIdeal.inertiaDeg' w.asIdeal)))).subgroupOf
        (coprimeToModulus k 𝔣)).index
    ∣ ((narrowRaySubgroup k 𝔣).subgroupOf (coprimeToModulus k 𝔣) ⊔
        ((coprimeToModulus M (𝔣.map (algebraMap (𝓞 k) (𝓞 M)))).map
          (raySymbolUnitsHom M (fun u : HeightOneSpectrum (𝓞 M) =>
            primeUnit k (u.under (𝓞 k)) ^ ((u.under (𝓞 k)).asIdeal.inertiaDeg' u.asIdeal)))).subgroupOf
          (coprimeToModulus k 𝔣)).index
      * ((narrowRaySubgroup M (𝔣.map (algebraMap (𝓞 k) (𝓞 M)))).subgroupOf
            (coprimeToModulus M (𝔣.map (algebraMap (𝓞 k) (𝓞 M)))) ⊔
          ((coprimeToModulus E ((𝔣.map (algebraMap (𝓞 k) (𝓞 M))).map (algebraMap (𝓞 M) (𝓞 E)))).map
            (raySymbolUnitsHom E (fun w : HeightOneSpectrum (𝓞 E) =>
              primeUnit M (w.under (𝓞 M)) ^ ((w.under (𝓞 M)).asIdeal.inertiaDeg' w.asIdeal)))).subgroupOf
            (coprimeToModulus M (𝔣.map (algebraMap (𝓞 k) (𝓞 M))))).index := by p2m_exact_reverting @_root_.P2MW.S_M4aKummer_normClassIndex_dvd_mul_of_tower.solution
