import RequestProject.Reuse.WittCharPModuleChosenTangentLinear
import RequestProject.Reuse.WittCharPRestrictedLocalRing
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Free

/-! Finite basis of the actual chosen base tangent,
using its existing native Module structure. Locality is derived from the
original nilpotent residue setup, not assumed. No universal element,
first-order polynomial comparison, or representation is asserted. -/
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

include hact hD in
/-- The actual chosen tangent has a finite basis under precisely the original assumptions. -/
theorem wittCharPModuleChosenTangentAtBase_exists_finBasis :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ∃ r : ℕ, Nonempty (Module.Basis (Fin r) A
    (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  let T := wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  have hfp := wittCharPModuleChosenTangentAtBase_finite_projective
    p A k ρ hρ n hn P Q hIP D F hact hD hproj
  letI : Module.Finite A T := hfp.1
  letI : Module.Projective A T := hfp.2
  letI : IsLocalRing A := wittTest_isLocalRing A k ρ hρ n hn
  letI : Module.Flat A T := Module.Flat.of_projective
  letI : Module.Free A T := Module.free_of_flat_of_isLocalRing
  exact ⟨Module.finrank A T, ⟨Module.finBasis A T⟩⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentAtBase_exists_finBasis
#print axioms VasiuICM.wittCharPModuleChosenTangentAtBase_exists_finBasis
