import RequestProject.Foundations.IntegralBirationalScheme
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Extending a clopen piece of the generic part by idempotents (`π`-normal schemes)

`Y` a scheme with a global section `π` such that on every affine open `V` the restriction of `π` is a
non-zero-divisor and `Γ(Y,V)` is integrally closed in `Γ(Y,V)[1/π]` (the `π`-normality that Va3 uses
flatness and normality over a discrete valuation ring for; it holds at every level of a full model
with finite transitions, `Va3/LevelRegularAll.lean`). Let `Z` be open and closed in the generic part
`D(π)`. Then the closure of `Z` is open and closed in `Y` and meets `D(π)` in `Z`
(`isClopen_closure_of_piNormal`): an idempotent of `Γ(Y,V)[1/π]` is integral over `Γ(Y,V)`, hence
comes from an idempotent of `Γ(Y,V)`.
-/

namespace VasiuICM.IntegralBirational

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- **Idempotents of `A[1/s]` come from `A`**, for `A` without `s`-torsion and integrally closed in
`A[1/s]`. -/
theorem exists_idempotent_of_away {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (s : A)
    [IsLocalization.Away s L] (htors : ∀ (n : ℕ) (a : A), s ^ n * a = 0 → a = 0)
    (hcl : ∀ x : L, IsIntegral A x → ∃ a : A, algebraMap A L a = x) (e : L)
    (he : IsIdempotentElem e) : ∃ a : A, IsIdempotentElem a ∧ algebraMap A L a = e := by
  have hint : IsIntegral A e := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X,
      Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_X_le (by exact_mod_cast
        (show (1 : ℕ) < 2 by norm_num))), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    rw [sq, he.eq, sub_self]
  obtain ⟨a, rfl⟩ := hcl e hint
  refine ⟨a, ?_, rfl⟩
  have h0 : algebraMap A L (a * a - a) = 0 := by
    rw [map_sub, map_mul, he.eq, sub_self]
  obtain ⟨⟨_, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) L _).1 h0
  exact sub_eq_zero.1 (htors n _ hm)

/-- **Clopen pieces of the generic part extend** (scheme form). -/
theorem isClopen_closure_of_piNormal {Y : Scheme.{u}} (π : Γ(Y, ⊤))
    (htors : ∀ V : Y.Opens, IsAffineOpen V → ∀ (n : ℕ) (r : Γ(Y, V)),
      resTo π V ^ n * r = 0 → r = 0)
    (hclosed : ∀ V : Y.Opens, IsAffineOpen V → ∀ x : Γ(Y, Y.basicOpen (resTo π V)),
      IsIntegral Γ(Y, V) x → ∃ a : Γ(Y, V), algebraMap _ _ a = x)
    (hdense : ∀ V : Y.Opens, IsAffineOpen V →
      (V : Set Y) ⊆ closure ((V : Set Y) ∩ (Y.basicOpen π : Set Y)))
    (Z : Set Y) (hZo : IsOpen Z) (hZD : Z ⊆ Y.basicOpen π) (F : Set Y) (hF : IsClosed F)
    (hZF : Z = F ∩ Y.basicOpen π) :
    IsClopen (closure Z) ∧ closure Z ∩ Y.basicOpen π = Z := by
  -- the local pieces
  have hloc : ∀ V : Y.Opens, IsAffineOpen V →
      ∃ a : Γ(Y, V), IsIdempotentElem a ∧
        (Y.basicOpen a : Set Y) ∩ Y.basicOpen π = Z ∩ V := by
    intro V hV
    set s := resTo π V
    have hbs : (Y.basicOpen s : Set Y) = (V : Set Y) ∩ Y.basicOpen π := by
      simp only [s, resTo, Scheme.basicOpen_res]; rfl
    have hV' := hV.basicOpen s
    -- `Z ∩ V` is clopen in the affine open `D(s)`
    set T := hV'.fromSpec.base ⁻¹' Z
    have hT : IsClopen T := by
      refine ⟨?_, hZo.preimage hV'.fromSpec.base.hom.continuous⟩
      have : T = hV'.fromSpec.base ⁻¹' F := by
        ext p
        have hp : hV'.fromSpec.base p ∈ (Y.basicOpen s : Set Y) := by
          rw [← hV'.range_fromSpec]; exact ⟨p, rfl⟩
        rw [hbs] at hp
        simp only [T, Set.mem_preimage, hZF, Set.mem_inter_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, hp.2⟩⟩
      rw [this]
      exact hF.preimage hV'.fromSpec.base.hom.continuous
    obtain ⟨e, he, hTe⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hT
    haveI := hV.isLocalization_basicOpen s
    obtain ⟨a, ha, hae⟩ := exists_idempotent_of_away (L := Γ(Y, Y.basicOpen s)) s (htors V hV)
      (hclosed V hV) e he
    refine ⟨a, ha, ?_⟩
    have hle : Y.basicOpen e ≤ Y.basicOpen s := Y.basicOpen_le e
    -- `D(e) = Z ∩ D(s)`
    have hDe : (Y.basicOpen e : Set Y) = Z ∩ (Y.basicOpen s : Set Y) := by
      ext x
      constructor
      · intro hx
        have hxs : x ∈ Set.range hV'.fromSpec.base := by
          rw [hV'.range_fromSpec]; exact hle hx
        obtain ⟨p, rfl⟩ := hxs
        have hp : p ∈ (hV'.fromSpec ⁻¹ᵁ Y.basicOpen e : (Spec Γ(Y, Y.basicOpen s)).Opens) := hx
        rw [hV'.fromSpec_preimage_basicOpen] at hp
        have hpT : p ∈ T := by rw [hTe]; exact hp
        exact ⟨hpT, hle hx⟩
      · rintro ⟨hxZ, hxs⟩
        have hxs' : x ∈ Set.range hV'.fromSpec.base := by
          rw [hV'.range_fromSpec]; exact hxs
        obtain ⟨p, rfl⟩ := hxs'
        have hpT : p ∈ T := hxZ
        rw [hTe] at hpT
        have : p ∈ (hV'.fromSpec ⁻¹ᵁ Y.basicOpen e : (Spec Γ(Y, Y.basicOpen s)).Opens) := by
          rw [hV'.fromSpec_preimage_basicOpen]; exact hpT
        exact this
    have hres : Y.basicOpen e = Y.basicOpen s ⊓ Y.basicOpen a := by
      rw [← hae]
      exact Scheme.basicOpen_res Y a (homOfLE (Y.basicOpen_le s)).op
    have hav : (Y.basicOpen a : Set Y) ⊆ V := Y.basicOpen_le a
    ext x
    constructor
    · rintro ⟨hxa, hxD⟩
      have hxs : x ∈ (Y.basicOpen s : Set Y) := by rw [hbs]; exact ⟨hav hxa, hxD⟩
      have : x ∈ (Y.basicOpen e : Set Y) := by
        rw [hres]; exact ⟨hxs, hxa⟩
      rw [hDe] at this
      exact ⟨this.1, hav hxa⟩
    · rintro ⟨hxZ, hxV⟩
      have hxs : x ∈ (Y.basicOpen s : Set Y) := by rw [hbs]; exact ⟨hxV, hZD hxZ⟩
      have : x ∈ (Y.basicOpen e : Set Y) := by rw [hDe]; exact ⟨hxZ, hxs⟩
      rw [hres] at this
      exact ⟨this.2, hZD hxZ⟩
  -- closure `Z` meets every affine open in a basic open
  have hcl : ∀ V : Y.Opens, ∀ hV : IsAffineOpen V, ∀ a : Γ(Y, V), IsIdempotentElem a →
      (Y.basicOpen a : Set Y) ∩ Y.basicOpen π = Z ∩ V → closure Z ∩ V = Y.basicOpen a := by
    intro V hV a ha haZ
    have hav : (Y.basicOpen a : Set Y) ⊆ V := Y.basicOpen_le a
    ext x
    constructor
    · rintro ⟨hxc, hxV⟩
      by_contra hxa
      have hcov : V ≤ Y.basicOpen a ⊔ Y.basicOpen (1 - a) := by
        have := Y.basicOpen_add_le a (1 - a)
        rwa [add_sub_cancel, Scheme.basicOpen_one] at this
      have hx1 : x ∈ (Y.basicOpen (1 - a) : Set Y) := by
        rcases hcov hxV with h | h
        · exact absurd h hxa
        · exact h
      obtain ⟨y, hy1, hyZ⟩ := mem_closure_iff.1 hxc _ (Y.basicOpen (1 - a)).isOpen hx1
      have hyV : y ∈ (V : Set Y) := Y.basicOpen_le (1 - a) hy1
      have hya : y ∈ (Y.basicOpen a : Set Y) := by
        have : y ∈ Z ∩ V := ⟨hyZ, hyV⟩
        rw [← haZ] at this; exact this.1
      have hdisj : Y.basicOpen (a * (1 - a)) = ⊥ := by
        rw [mul_sub, mul_one, ha.eq, sub_self, Scheme.basicOpen_zero]
      rw [Scheme.basicOpen_mul] at hdisj
      have : y ∈ ((Y.basicOpen a ⊓ Y.basicOpen (1 - a) : Y.Opens) : Set Y) := ⟨hya, hy1⟩
      rw [hdisj] at this
      exact this
    · intro hxa
      refine ⟨mem_closure_iff.2 fun o ho hxo => ?_, hav hxa⟩
      have hxd := hdense V hV (hav hxa)
      obtain ⟨y, ⟨hyo, hya⟩, hyVD⟩ := mem_closure_iff.1 hxd _ (ho.inter (Y.basicOpen a).isOpen)
        ⟨hxo, hxa⟩
      have : y ∈ Z ∩ V := by rw [← haZ]; exact ⟨hya, hyVD.2⟩
      exact ⟨y, hyo, this.1⟩
  refine ⟨⟨isClosed_closure, ?_⟩, ?_⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    obtain ⟨a, ha, haZ⟩ := hloc V hV
    refine ⟨Y.basicOpen a, fun y hy => ?_, (Y.basicOpen a).isOpen, ?_⟩
    · have : y ∈ closure Z ∩ V := by rw [hcl V hV a ha haZ]; exact hy
      exact this.1
    · rw [← hcl V hV a ha haZ]; exact ⟨hx, hxV⟩
  · refine Set.Subset.antisymm ?_ fun x hx => ⟨subset_closure hx, hZD hx⟩
    rintro x ⟨hxc, hxD⟩
    have : x ∈ F := closure_minimal (fun y hy => (hZF ▸ hy : y ∈ F ∩ _).1) hF hxc
    rw [hZF]; exact ⟨this, hxD⟩

end VasiuICM.IntegralBirational
