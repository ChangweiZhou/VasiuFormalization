import RequestProject.Reuse.WittCharPModuleChosenTangentFiniteBasis
/-! Native module/context/scalar readbacks. -/
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM.ChosenTangentFiniteBasisConsumer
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
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ∃ r : ℕ, Nonempty (Module.Basis (Fin r) A
    (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj)) :=
  wittCharPModuleChosenTangentAtBase_exists_finBasis p A k ρ hρ n hn P Q hIP D F hact hD

-- Literal existing A-module scalar action equals the actual tangent map of scalar multiplication.
include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj),
    a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD
      A A (a • (LinearMap.id : A →ₗ[A] A)) hproj z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn P Q hIP D F hact hD A hproj

-- No alternate carrier: chosen tangent is literally the chosen cokernel on A with zero product.
include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) =
    wittCharPUnitizationChosenCokernel p A k ρ hρ n hn (VasiuSquareZeroModule.Carrier A)
      (squareZeroModuleNilObject A A).nilpotent P Q hIP D F hact hD hproj := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  rfl

-- Actual nil-functor value on the square-zero base module, with the native type.
include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  ((squareZeroModuleNilFunctor A ⋙ wittCharPAugmentationNilFunctor p A k ρ hρ n hn
      P Q hIP D F hact hD hproj).obj (ModuleCat.of A A) : Type (max uA uP)) =
      wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  exact wittCharPModuleChosenTangent_functor_obj p A k ρ hρ n hn P Q hIP D F hact hD A hproj

-- Basis existence after introducing the native local instances, with no local-ring premise.
include hact hD in
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj;
  Nonempty (Module.Basis
    (Fin (Module.finrank A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj))) A
    (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD A hproj
  obtain ⟨r, ⟨b⟩⟩ := wittCharPModuleChosenTangentAtBase_exists_finBasis
    p A k ρ hρ n hn P Q hIP D F hact hD hproj
  letI : Module.Free A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) :=
    Module.Free.of_basis b
  letI : Module.Finite A (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD A hproj) :=
    (wittCharPModuleChosenTangentAtBase_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).1
  letI : Nontrivial A := ρ.domain_nontrivial
  exact ⟨Module.finBasis A _⟩

end VasiuICM.ChosenTangentFiniteBasisConsumer
