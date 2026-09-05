/-
Adapted from Anthropic's `fermats-last-theorem` repository at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, file
`Theorems/Thm_Algebra_exists_weilRestriction_points_equiv.lean`
(source SHA-256 `00614fadc3d87d6b57e199012fe1941e9882166be535d2af6b9f2d8980062456`).
Apache-2.0; only module import paths were changed for this standalone port.
-/

import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilRestriction.P2M.Sol.S_Algebra_exists_weilRestriction_points_equiv

set_option autoImplicit false

open scoped TensorProduct

universe u

theorem Algebra.exists_weilRestriction_points_equiv
    (A : Type u) [CommRing A] (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B]
    (H : Type u) [CommRing H] [Algebra B H] :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra A W),
      ∃ e : ∀ (T : Type u) [CommRing T] [Algebra A T], (W →ₐ[A] T) ≃ (H →ₐ[B] (B ⊗[A] T)),
        ∀ (T T' : Type u) [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T'] (u : T →ₐ[A] T')
          (f : W →ₐ[A] T), e T' (u.comp f) = (Algebra.TensorProduct.map (AlgHom.id B B) u).comp (e T f) := by p2m_exact_reverting @_root_.P2MW.S_Algebra_exists_weilRestriction_points_equiv.solution
