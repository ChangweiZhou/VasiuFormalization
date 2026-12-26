import RequestProject.Va3.InvarianceTransfer

/-!
# Invariant sections from the generic fibre

Let `q : X ⟶ Y` be invariant under maps `σ i : X ⟶ X`, and `g : Y ⟶ S` with `π ∈ Γ(S, ⊤)`.
Write `Y_η = g⁻¹ D(π)` for the generic fibre. If on every open of `Y_η` the invariant sections
of `X` come from `Y` (the generic fibre statement, Va3 3.2.15 over `E(G,X)`), then on every
affine open `W` of `Y` an invariant section of `X` over `q⁻¹ W`, after multiplying by a power of
`π`, comes from `W`. This turns the elementwise generic input of `isGood_fullModel` into a
statement about the generic fibre alone.
-/

namespace VasiuICM.GenericFibreInvariants

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open VasiuICM.InvarianceTransfer

universe u

variable {ι : Type*} {X Y S : Scheme.{u}} (σ : ι → (X ⟶ X)) (q : X ⟶ Y) (hq : ∀ i, σ i ≫ q = q)

/-- Restriction commutes with the maps `secMap`. -/
theorem secMap_res (i : ι) {O W : Y.Opens} (h : O ≤ W) (b : Γ(X, q ⁻¹ᵁ W)) :
    X.presheaf.map (homOfLE (q.preimage_mono h)).op (secMap σ q hq i W b) =
      secMap σ q hq i O (X.presheaf.map (homOfLE (q.preimage_mono h)).op b) := by
  simp only [secMap]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE]

/-- **Invariant sections from the generic fibre.** -/
theorem exists_pow_mul_of_generic [IsAffineHom q] (g : Y ⟶ S) (π : Γ(S, ⊤))
    (hgen : ∀ O : Y.Opens, O ≤ g ⁻¹ᵁ S.basicOpen π → ∀ b : Γ(X, q ⁻¹ᵁ O),
      (∀ i, secMap σ q hq i O b = b) → ∃ a : Γ(Y, O), q.app O a = b)
    (W : Y.Opens) (hW : IsAffineOpen W) (b : Γ(X, q ⁻¹ᵁ W))
    (hb : ∀ i, secMap σ q hq i W b = b) :
    ∃ (m : ℕ) (a : Γ(Y, W)), q.app W (g.appLE ⊤ W le_top π) ^ m * b = q.app W a := by
  set r : Γ(Y, W) := g.appLE ⊤ W le_top π
  set O : Y.Opens := Y.basicOpen r
  have hOW : O ≤ W := Y.basicOpen_le r
  have hOη : O ≤ g ⁻¹ᵁ S.basicOpen π := by
    have : O = W ⊓ g ⁻¹ᵁ S.basicOpen π := Scheme.basicOpen_appLE g W ⊤ le_top π
    rw [this]; exact inf_le_right
  set res := X.presheaf.map (homOfLE (q.preimage_mono hOW)).op
  have hres : ∀ i, secMap σ q hq i O (res b) = res b := fun i => by
    rw [← secMap_res σ q hq i hOW b, hb i]
  obtain ⟨a', ha'⟩ := hgen O hOη (res b) hres
  -- `Γ(Y, O)` is the localization of `Γ(Y, W)` at `r`
  letI := hW.isLocalization_basicOpen r
  obtain ⟨⟨a, _, ⟨m, rfl⟩⟩, ham⟩ := IsLocalization.surj (Submonoid.powers r) a'
  simp only at ham
  -- `q⁻¹ O` is the basic open of `q.app W r` in the affine `q⁻¹ W`
  have hV : IsAffineOpen (q ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
  set r' : Γ(X, q ⁻¹ᵁ W) := q.app W r
  have hO' : q ⁻¹ᵁ O = X.basicOpen r' := Scheme.preimage_basicOpen q r
  -- naturality of `q.app`
  have hnat : ∀ c : Γ(Y, W),
      q.app O (Y.presheaf.map (homOfLE hOW).op c) = res (q.app W c) := fun c => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  have key : res (r' ^ m * b) = res (q.app W a) := by
    have h1 := congrArg (q.app O) ham
    simp only [map_mul, map_pow] at h1
    rw [ha'] at h1
    rw [map_mul, map_pow]
    have e1 : q.app O (algebraMap Γ(Y, W) Γ(Y, O) r) = res r' := hnat r
    have e2 : q.app O (algebraMap Γ(Y, W) Γ(Y, O) a) = res (q.app W a) := hnat a
    rw [e1, e2] at h1
    rw [← h1, mul_comm]
  -- `res` is the localization map at `r'`
  have hloc : ∀ x y : Γ(X, q ⁻¹ᵁ W), res x = res y →
      ∃ k : ℕ, r' ^ k * x = r' ^ k * y := by
    intro x y hxy
    letI := hV.isLocalization_basicOpen r'
    have hxy' : algebraMap Γ(X, q ⁻¹ᵁ W) Γ(X, X.basicOpen r') x =
        algebraMap Γ(X, q ⁻¹ᵁ W) Γ(X, X.basicOpen r') y := by
      have := congrArg (X.presheaf.map (eqToHom hO'.symm).op) hxy
      simp only [res, ← CommRingCat.comp_apply, ← Functor.map_comp] at this
      exact this
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r') _).1 hxy'
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hloc _ _ key
  refine ⟨k + m, r ^ k * a, ?_⟩
  rw [map_mul, map_pow, pow_add, mul_assoc]
  exact hk
end VasiuICM.GenericFibreInvariants
