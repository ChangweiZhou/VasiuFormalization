/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, under Apache-2.0.
See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; compatibility
adjustments target Lean/Mathlib 4.28.0.
-/
import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.OpenImmersion.P2M.Sol.S_AlgebraicGeometry_isOpen_irreducibleComponent_of_isDomain_stalk

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    IsOpen (irreducibleComponent x) ∧ ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = irreducibleComponent x := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_isOpen_irreducibleComponent_of_isDomain_stalk.solution
