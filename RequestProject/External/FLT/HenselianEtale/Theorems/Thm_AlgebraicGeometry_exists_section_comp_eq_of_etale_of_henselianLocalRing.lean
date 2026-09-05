/-
Adapted from Anthropic's `fermats-last-theorem` repository at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, file
`Theorems/Thm_AlgebraicGeometry_exists_section_comp_eq_of_etale_of_henselianLocalRing.lean`
(source SHA-256 `183ec1d219b4e4535b8e59d035aef2a1dc238249bddf491b74d70d7f4f53633a`).
Apache-2.0; only module import paths were changed for this standalone port.
-/

import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.HenselianEtale.P2M.Sol.S_AlgebraicGeometry_exists_section_comp_eq_of_etale_of_henselianLocalRing

open CategoryTheory

universe u

theorem AlgebraicGeometry.exists_section_comp_eq_of_etale_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [AlgebraicGeometry.Etale f]
    (e : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ X)
    (he : e ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ X, s ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s = e := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_exists_section_comp_eq_of_etale_of_henselianLocalRing.solution
