import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardCompatibleBasis

/-! # Finite locally free actual principal-parts pushforward

For every base point a produced affine neighborhood carries n original
principal-parts pushforward sections whose restrictions are a basis on
every smaller open. No global liftability or cohomology vanishing is assumed.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identity_principal_parts_pushforward_local_frames
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ,
        let M := (Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n)
        ∃ e : Fin n → Γ(M, V.1),
          ∀ (W : (Spec (CommRingCat.of R)).Opens) (hWV : W ≤ V.1),
            ∃ b : Module.Basis (Fin n) Γ(Spec (CommRingCat.of R), W) Γ(M, W),
              ∀ i, b i = M.presheaf.map (homOfLE hWV).op (e i) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, hdf, hjets⟩ :=
    A.exists_identity_truncated_jet_coordinates s
  refine ⟨V, hs, ?_⟩
  intro n
  have hpow : (A.one.ker ^ n).ideal U = Ideal.span {t ^ n} := by
    change (A.one.ker.ideal U) ^ n = Ideal.span {t ^ n}
    rw [hI, Ideal.span_singleton_pow]
  let ξ := (A.one.ker ^ n).regularEquationSection U (t ^ n) hpow
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    (A.one.ker ^ n).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(A.carrier, U.1)).pow_mem ht n) hpow
  let η : Γ(A.identityDivisorModule n, U.1) := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
      (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η := by
    change Scheme.Modules.Hom.app (A.one.ker ^ n).unitToDualModules U.1
      (1 : Γ(A.carrier, U.1)) = _
    rw [(A.one.ker ^ n).unitToDualModules_app_one_dualFrame ξ hξ]
    rw [(A.one.ker ^ n).toModulesι_regularEquationSection U (t ^ n) hpow]
  exact A.identity_principal_parts_pushforward_compatible_basis_on_chart
    U V hUV hpre t ht hI n η hη hcan

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_pushforward_local_frames
