import RequestProject.Vasiu.IdentityPrincipalPartsBaseDerivedLinear
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardLocalFrames

/-! # Actual coefficient vectors and the derived obstruction

The already constructed compatible bases of the actual principal-parts
pushforward give a linear obstruction on the finite coefficient vectors on
every base subopen. Its vanishing means an actual positive-divisor lift.
No dimension or vanishing assertion about the target cohomology is supplied.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityPrincipalParts_coefficient_obstruction
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ,
        let M := (Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n)
        ∃ e : Fin n → Γ(M, V.1),
          ∀ (W : (Spec (CommRingCat.of R)).Opens) (hWV : W ≤ V.1),
            ∃ b : Module.Basis (Fin n) Γ(Spec (CommRingCat.of R), W) Γ(M, W),
              (∀ i, b i = M.presheaf.map (homOfLE hWV).op (e i)) ∧
              ∃ δ : (Fin n → Γ(Spec (CommRingCat.of R), W))
                  →ₗ[Γ(Spec (CommRingCat.of R), W)] A.identityPrincipalPartsBaseDerivedH1 W,
                (∀ a, δ a = A.identityPrincipalPartsBaseDerivedLinear n W (b.equivFun.symm a)) ∧
                ∀ a, δ a = 0 ↔
                  ∃ w : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ W),
                    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n)
                      (A.hom ⁻¹ᵁ W) w = b.equivFun.symm a := by
  obtain ⟨V, hs, H⟩ := A.exists_identity_principal_parts_pushforward_local_frames s
  refine ⟨V, hs, ?_⟩
  intro n
  obtain ⟨e, He⟩ := H n
  refine ⟨e, ?_⟩
  intro W hWV
  obtain ⟨b, hb⟩ := He W hWV
  refine ⟨b, hb, (A.identityPrincipalPartsBaseDerivedLinear n W).comp
    b.equivFun.symm.toLinearMap, fun a => rfl, ?_⟩
  intro a
  exact A.identityPrincipalPartsBaseDerivedLinear_eq_zero_iff n W (b.equivFun.symm a)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_coefficient_obstruction
