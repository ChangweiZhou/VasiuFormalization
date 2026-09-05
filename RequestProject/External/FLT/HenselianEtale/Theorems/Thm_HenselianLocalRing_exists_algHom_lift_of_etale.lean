/-
Adapted from Anthropic's `fermats-last-theorem` repository at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, file
`Theorems/Thm_HenselianLocalRing_exists_algHom_lift_of_etale.lean`
(source SHA-256 `9fae560ed0db44fdf690a32151e3d23763a78aaa6b7b62e80a8bb8d3dbfd4d91`).
Apache-2.0; only module import paths were changed for this standalone port.
-/

import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.HenselianEtale.P2M.Sol.S_HenselianLocalRing_exists_algHom_lift_of_etale

universe u
theorem HenselianLocalRing.exists_algHom_lift_of_etale
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (φ : S →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s : S, algebraMap R (IsLocalRing.ResidueField R) (ψ s) = φ s := by p2m_exact_reverting @_root_.P2MW.S_HenselianLocalRing_exists_algHom_lift_of_etale.solution
