import RequestProject.Vasiu.AbelianCurveGlobalDifferentialSections

/-! # Identity evaluation detects original global differentials

A produced global differential frame remains a frame at the actual identity.
Original global functions are constants, so a differential whose identity
pullback vanishes is zero. This is the geometric vanishing behind positive
identity twists in curve duality; no H1 rank or duality is assumed.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual identity pullback detects vanishing of a global differential. -/
theorem global_differential_eq_zero_of_identity_pullback
    (s : Γ(A.hom.kaehler, ⊤))
    (hs : Scheme.Modules.pullbackLocalSection A.one s = 0) : s = 0 := by
  obtain ⟨ω, hω⟩ := A.exists_global_differential_frame
  obtain ⟨a, ha⟩ := (A.globalDifferentialSectionsEquiv ω hω).surjective s
  change A.hom.appTop a • ω = s at ha
  rw [← ha, Scheme.Modules.pullbackLocalSection_smul] at hs
  have hcomp : A.one.appTop (A.hom.appTop a) = a := by
    have h := ConcreteCategory.congr_hom
      (show A.hom.appTop ≫ A.one.appTop = 𝟙 _ from by
        rw [← Scheme.Hom.comp_appTop, A.one_hom, Scheme.Hom.id_appTop]) a
    exact h
  change HSMul.hSMul (α := Γ(Spec (CommRingCat.of K), ⊤))
    (β := Γ((Scheme.Modules.pullback A.one).obj A.hom.kaehler, ⊤))
    (A.one.appTop (A.hom.appTop a))
    (Scheme.Modules.pullbackLocalSection A.one ω) = 0 at hs
  rw [hcomp] at hs
  have hf := hω.pullbackLocalSection A.one
  have hz : a = 0 := by
    apply (hf.smul_eq_zero_iff (W := ⊤) le_rfl le_rfl a).mp
    change HSMul.hSMul (α := Γ(Spec (CommRingCat.of K), ⊤))
      (β := Γ((Scheme.Modules.pullback A.one).obj A.hom.kaehler, ⊤)) a
      (((Scheme.Modules.pullback A.one).obj A.hom.kaehler).presheaf.map
        (𝟙 (op ⊤)) (Scheme.Modules.pullbackLocalSection A.one ω)) = 0
    rw [CategoryTheory.Functor.map_id]
    exact hs
  rw [← ha, hz, map_zero, zero_smul]

/-- Restriction to the original identity is injective on global differentials. -/
theorem global_differential_identity_pullback_injective :
    Function.Injective (fun s : Γ(A.hom.kaehler, ⊤) =>
      Scheme.Modules.pullbackLocalSection A.one s) := by
  intro s t hst
  dsimp only at hst
  apply sub_eq_zero.mp
  apply A.global_differential_eq_zero_of_identity_pullback (s - t)
  rw [Scheme.Modules.pullbackLocalSection_sub, hst, sub_self]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.global_differential_eq_zero_of_identity_pullback
#print axioms VasiuICM.AbelianSchemeCore.global_differential_identity_pullback_injective
