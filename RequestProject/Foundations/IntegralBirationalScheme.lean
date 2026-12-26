import RequestProject.Foundations.IntegralBirationalIso
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# An integral morphism, an isomorphism over `D(π)`, onto a `π`-normal target is an isomorphism

Scheme form of `IntegralBirational.bijective_algebraMap_of_isLocalization`, for "`g₁`, `g₂` are
isomorphisms" in [Va3, 3.4.1] and the normality route to 6.2.3 direction 1. Let `g : X → Y` be
integral and `π ∈ Γ(Y, ⊤)` (the image of a uniformizer). Suppose, on every affine open `V ⊆ Y`:
`Γ(Y,V)` and `Γ(X, g⁻¹V)` have no `π`-torsion and `Γ(Y,V)` is integrally closed in `Γ(Y, V)[1/π]`;
and `g` is an isomorphism over every affine open inside `D(π)` (the generic fibre). Then `g` is an
isomorphism.
-/

namespace VasiuICM.IntegralBirational

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- The restriction of a global section to an open. -/
noncomputable abbrev resTo {Y : Scheme.{u}} (π : Γ(Y, ⊤)) (V : Y.Opens) : Γ(Y, V) :=
  Y.presheaf.map (homOfLE le_top).op π

/-- Variant over a covering family of affine opens of the target. -/
theorem isIso_of_isIntegralHom_of_cover {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g]
    (π : Γ(Y, ⊤)) {ι : Type*} (U : ι → Y.Opens) (hUa : ∀ i, IsAffineOpen (U i))
    (hU : ⨆ i, U i = ⊤)
    (hgen : ∀ W : Y.Opens, IsAffineOpen W → W ≤ Y.basicOpen π → IsIso (g.app W))
    (htorsY : ∀ i (n : ℕ) (r : Γ(Y, U i)), resTo π (U i) ^ n * r = 0 → r = 0)
    (htorsX : ∀ i (n : ℕ) (r : Γ(X, g ⁻¹ᵁ U i)),
      g.app (U i) (resTo π (U i)) ^ n * r = 0 → r = 0)
    (hclosed : ∀ i, ∀ x : Γ(Y, Y.basicOpen (resTo π (U i))), IsIntegral Γ(Y, U i) x →
        ∃ a : Γ(Y, U i), algebraMap _ _ a = x) :
    IsIso g := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    U hU fun i => ?_
  change IsIso (g ∣_ U i)
  rw [isIso_morphismRestrict_iff_isIso_app g (hUa i), ConcreteCategory.isIso_iff_bijective]
  have hV := hUa i
  set V := U i
  have htorsY := htorsY i
  have htorsX := htorsX i
  have hclosed := hclosed i
  set s := resTo π V
  letI : Algebra Γ(Y, V) Γ(X, g ⁻¹ᵁ V) := (g.app V).hom.toAlgebra
  haveI : Algebra.IsIntegral Γ(Y, V) Γ(X, g ⁻¹ᵁ V) := ⟨g.isIntegral_app V hV⟩
  haveI := hV.isLocalization_basicOpen s
  haveI := (hV.preimage g).isLocalization_basicOpen (g.app V s)
  have hW : Y.basicOpen s ≤ Y.basicOpen π := by
    rw [Scheme.basicOpen_res]; exact inf_le_right
  have hpre : g ⁻¹ᵁ Y.basicOpen s = X.basicOpen (g.app V s) := Scheme.preimage_basicOpen g s
  let e : Γ(Y, Y.basicOpen s) ⟶ Γ(X, X.basicOpen (g.app V s)) :=
    g.app (Y.basicOpen s) ≫ X.presheaf.map (eqToHom hpre.symm).op
  have hiso : IsIso (g.app (Y.basicOpen s)) := hgen _ (hV.basicOpen s) hW
  refine bijective_algebraMap_of_isLocalization (A := Γ(Y, V)) (B := Γ(X, g ⁻¹ᵁ V)) s e.hom
    ?_ ?_ ?_ hclosed ?_
  · intro a
    change (Y.presheaf.map _ ≫ g.app _ ≫ X.presheaf.map _).hom a =
      (g.app V ≫ X.presheaf.map _).hom a
    rw [g.naturality_assoc, ← Functor.map_comp]
    rfl
  · refine IsLocalization.injective (M := Submonoid.powers s) _ ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun r hr => htorsY n r (by simpa [mul_comm] using hr),
      fun r hr => htorsY n r (by simpa [mul_comm] using hr)⟩
  · refine IsLocalization.injective (M := Submonoid.powers (g.app V s)) _ ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun r hr => htorsX n r hr,
      fun r hr => htorsX n r (by rw [mul_comm]; exact hr)⟩
  · exact (ConcreteCategory.isIso_iff_bijective e).mp inferInstance

theorem isIso_of_isIntegralHom {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g] (π : Γ(Y, ⊤))
    (hgen : ∀ W : Y.Opens, IsAffineOpen W → W ≤ Y.basicOpen π → IsIso (g.app W))
    (htorsY : ∀ V : Y.Opens, IsAffineOpen V → ∀ (n : ℕ) (r : Γ(Y, V)),
      resTo π V ^ n * r = 0 → r = 0)
    (htorsX : ∀ V : Y.Opens, IsAffineOpen V → ∀ (n : ℕ) (r : Γ(X, g ⁻¹ᵁ V)),
      g.app V (resTo π V) ^ n * r = 0 → r = 0)
    (hclosed : ∀ V : Y.Opens, IsAffineOpen V →
      ∀ x : Γ(Y, Y.basicOpen (resTo π V)), IsIntegral Γ(Y, V) x →
        ∃ a : Γ(Y, V), algebraMap _ _ a = x) :
    IsIso g :=
  isIso_of_isIntegralHom_of_cover g π (fun V : Y.affineOpens => (V : Y.Opens)) (fun V => V.2)
    (iSup_affineOpens_eq_top Y) hgen (fun V => htorsY V V.2) (fun V => htorsX V V.2)
    (fun V => hclosed V V.2)

end VasiuICM.IntegralBirational
