import RequestProject.Vasiu.ModuleFramePrincipalParts
import RequestProject.Vasiu.PrincipalAugmentationRationalResidue

/-! # Global-section principal parts retain their actual local numerator

Naturality of the original sheaf projection identifies the chart quotient
of the principal part of a global section with the coefficient of its
literal restriction in the supplied original frame. The existing rational
Taylor comparison then computes its residue in the actual local fraction
field. The chart restriction injectivity and representative equation are
exactly the conclusions of the published principal-parts chart comparison.

No residue vanishing or global reciprocity is an input or conclusion.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM

section OverRing

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
  {B : Type u} [CommRing B] [Algebra B Γ(X, U)]
  [Module B Γ(N, V)]

/-- With the actual Cartier normalization retained, taking the frame
coefficient and dividing by t^n sends an original regular section to its
literal image in the local fraction field. This rules out a hidden unit
rescaling in interpreting a divisor-section coefficient as a rational germ. -/
theorem frameRationalGerm_canonicalSection
    (i : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U)
    (t : Γ(X, U)) (n : ℕ)
    (hcan : Scheme.Modules.Hom.app i U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) (t ^ n) η)
    {D : Type u} [CommRing D] [IsDomain D]
    (φ : Γ(X, U) →+* D) (hφt : φ t ≠ 0) (a : Γ(X, U)) :
    algebraMap D (FractionRing D)
        (φ ((Scheme.Modules.frameSelfEquiv η hη).symm
          (Scheme.Modules.Hom.app i U a))) /
      algebraMap D (FractionRing D) (φ t) ^ n =
        algebraMap D (FractionRing D) (φ a) := by
  have hi : Scheme.Modules.Hom.app i U a =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) (a * t ^ n) η := by
    have hh := Scheme.Modules.Hom.app_smul i a (1 : Γ(X, U))
    simpa only [smul_eq_mul, mul_one, hcan, mul_smul] using! hh
  have hc : (Scheme.Modules.frameSelfEquiv η hη).symm
      (Scheme.Modules.Hom.app i U a) = a * t ^ n := by
    apply (Scheme.Modules.frameSelfEquiv η hη).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hi
  have hnonzero : algebraMap D (FractionRing D) (φ t) ≠ 0 := by
    intro hz
    apply hφt
    apply IsFractionRing.injective D (FractionRing D)
    simpa only [map_zero] using! hz
  rw [hc, map_mul, map_pow, map_mul, map_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero n hnonzero)]

/-- A global section's actual principal-part quotient is the class of its
restricted frame coefficient. Only the existing chart comparison is used. -/
theorem globalSection_principalPart_frame_quotient
    (q : M ⟶ N) (hUV : U ≤ V)
    (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U)
    (I : Ideal Γ(X, U))
    (E : Γ(N, V) ≃ₗ[B] Γ(X, U) ⧸ I)
    (hres : Function.Injective (N.presheaf.map (homOfLE hUV).op))
    (hE : ∀ c : Γ(X, U),
      N.presheaf.map (homOfLE hUV).op (E.symm (Ideal.Quotient.mk I c)) =
        Scheme.Modules.Hom.app q U
          (HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) c η))
    (w : Γ(M, V)) :
    E (Scheme.Modules.Hom.app q V w) =
      Ideal.Quotient.mk I
        ((Scheme.Modules.frameSelfEquiv η hη).symm
          (M.presheaf.map (homOfLE hUV).op w)) := by
  apply E.symm.injective
  rw [E.symm_apply_apply]
  apply hres
  rw [hE]
  have hn := ConcreteCategory.congr_hom
    (q.mapPresheaf.naturality (homOfLE hUV).op) w
  change N.presheaf.map (homOfLE hUV).op (Scheme.Modules.Hom.app q V w) =
    Scheme.Modules.Hom.app q U
      ((Scheme.Modules.frameSelfEquiv η hη)
        ((Scheme.Modules.frameSelfEquiv η hη).symm
          (M.presheaf.map (homOfLE hUV).op w)))
  rw [LinearEquiv.apply_symm_apply]
  exact hn.symm

end OverRing

section OverField

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
  {B : Type u} [Field B] [Algebra B Γ(X, U)]
  [Module B Γ(N, V)]

/-- The original global section, its actual projection, and its restricted
frame numerator give the same rational-germ residue. -/
theorem globalSection_principalPart_eq_stalk_rational_residue
    (q : M ⟶ N) (hUV : U ≤ V)
    (η : Γ(M, U)) (hη : Scheme.Modules.IsFrameOn η U)
    {D : Type u} [CommRing D] [IsDomain D] [Algebra B D]
    [IsNoetherianRing D] [IsLocalRing D]
    (σ : Γ(X, U) →ₐ[B] B) (τ : D →ₐ[B] B) (φ : Γ(X, U) →ₐ[B] D)
    (hφ : ∀ x : Γ(X, U), τ (φ x) = σ x) {t : Γ(X, U)}
    (ht : t ∈ nonZeroDivisors Γ(X, U)) (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t})
    (n : ℕ) (g : PowerSeries B)
    (E : Γ(N, V) ≃ₗ[B] Γ(X, U) ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1))
    (hres : Function.Injective (N.presheaf.map (homOfLE hUV).op))
    (hE : ∀ c : Γ(X, U),
      N.presheaf.map (homOfLE hUV).op
          (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
        Scheme.Modules.Hom.app q U
          (HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) c η))
    (w : Γ(M, V)) :
    let c := (Scheme.Modules.frameSelfEquiv η hη).symm
      (M.presheaf.map (homOfLE hUV).op w)
    principalAugmentationWeightedJetResidue σ ht hI n g
        (E (Scheme.Modules.Hom.app q V w)) =
      formalDifferentialResidue
        (principalAugmentationFractionTaylor τ hφt hJ
          (algebraMap D (FractionRing D) (φ c) /
            algebraMap D (FractionRing D) (φ t) ^ (n + 1)) *
          HahnSeries.ofPowerSeries ℤ B g) := by
  dsimp only
  rw [globalSection_principalPart_frame_quotient q hUV η hη _ E hres hE w]
  exact principalAugmentationWeightedJetResidue_eq_stalk_rational_residue
    σ τ φ hφ ht hφt hI hJ n g _

end OverField

end VasiuICM

#print axioms VasiuICM.globalSection_principalPart_frame_quotient
#print axioms VasiuICM.globalSection_principalPart_eq_stalk_rational_residue
#print axioms VasiuICM.frameRationalGerm_canonicalSection
