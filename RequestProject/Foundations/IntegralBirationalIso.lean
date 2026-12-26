import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# An integral map with the same generic fibre onto a normal base is an isomorphism

The affine heart of "`g₁`, `g₂` are isomorphisms" in the proof of [Va3, 3.4.1]: `g : 𝓜/Hᵢ → 𝓟ᵢ` is
integral, both sides are flat over `O_(v)` with the same generic fibre, and `𝓟ᵢ` is normal.

Affine form: let `A → B` be integral, `s ∈ A` (a uniformizer), `B` without `s`-torsion, `A → A_s`
injective, `A` integrally closed in `A_s`, and `A_s → B_s` bijective. Then `A → B` is bijective.
-/

namespace VasiuICM.IntegralBirational

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem bijective_algebraMap (s : A)
    (hAinj : Function.Injective (algebraMap A (Localization.Away s)))
    (hBinj : Function.Injective (algebraMap B (Localization.Away (algebraMap A B s))))
    (hclosed : ∀ x : Localization.Away s, IsIntegral A x → ∃ a : A, algebraMap A _ a = x)
    (hiso : Function.Bijective (Localization.awayMap (algebraMap A B) s)) :
    Function.Bijective (algebraMap A B) := by
  set e := Localization.awayMap (algebraMap A B) s
  have hcomm : ∀ a : A, e (algebraMap A _ a) = algebraMap B _ (algebraMap A B a) := fun a =>
    IsLocalization.map_eq _ a
  refine ⟨fun a a' h => hAinj (hiso.1 ?_), fun b => ?_⟩
  · rw [hcomm, hcomm, h]
  · obtain ⟨x, hx⟩ := hiso.2 (algebraMap B _ b)
    have hint : IsIntegral A x := by
      obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
      refine ⟨p, hp, hiso.1 ?_⟩
      rw [map_zero]
      have h1 : e (Polynomial.eval₂ (algebraMap A _) x p) =
          Polynomial.eval₂ ((algebraMap B _).comp (algebraMap A B)) (algebraMap B _ b) p := by
        rw [Polynomial.hom_eval₂, hx]
        congr 1
        ext a
        exact hcomm a
      rw [h1, ← Polynomial.hom_eval₂, hpb, map_zero]
    obtain ⟨a, ha⟩ := hclosed x hint
    refine ⟨a, hBinj ?_⟩
    rw [← hcomm, ha, hx]

/-- The same with arbitrary localizations `A'` of `A` and `B'` of `B` at `s` and its image, and a
compatible bijective map `A' → B'`. -/
theorem bijective_algebraMap_of_isLocalization (s : A) {A' B' : Type*} [CommRing A'] [CommRing B']
    [Algebra A A'] [IsLocalization.Away s A'] [Algebra B B']
    [IsLocalization.Away (algebraMap A B s) B'] (e : A' →+* B')
    (he : ∀ a : A, e (algebraMap A A' a) = algebraMap B B' (algebraMap A B a))
    (hAinj : Function.Injective (algebraMap A A'))
    (hBinj : Function.Injective (algebraMap B B'))
    (hclosed : ∀ x : A', IsIntegral A x → ∃ a : A, algebraMap A A' a = x)
    (he' : Function.Bijective e) :
    Function.Bijective (algebraMap A B) := by
  refine ⟨fun a a' h => hAinj (he'.1 ?_), fun b => ?_⟩
  · rw [he, he, h]
  · obtain ⟨x, hx⟩ := he'.2 (algebraMap B B' b)
    have hint : IsIntegral A x := by
      obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
      refine ⟨p, hp, he'.1 ?_⟩
      rw [map_zero]
      have h1 : e (Polynomial.eval₂ (algebraMap A A') x p) =
          Polynomial.eval₂ ((algebraMap B B').comp (algebraMap A B)) (algebraMap B B' b) p := by
        rw [Polynomial.hom_eval₂, hx]
        congr 1
        ext a
        exact he a
      rw [h1, ← Polynomial.hom_eval₂, hpb, map_zero]
    obtain ⟨a, ha⟩ := hclosed x hint
    refine ⟨a, hBinj ?_⟩
    rw [← he, ha, hx]

end VasiuICM.IntegralBirational

/-!
## Invariants of an integrally closed ring

If `R` has no `π`-torsion and is integrally closed in `R[1/π]`, and `S ⊆ R` is the subring of
elements fixed by a family of ring endomorphisms fixing `π`, then `S` has no `π`-torsion and is
integrally closed in `S[1/π]`. No freeness, finiteness or connectedness is needed.
-/

namespace VasiuICM.IntegralBirational

variable {R : Type*} [CommRing R] {ι : Type*} (σ : ι → R →+* R) (S : Subring R)
  (hS : ∀ r, r ∈ S ↔ ∀ i, σ i r = r) (π : S)

include hS in
theorem invariants_integrallyClosed
    (hRtors : ∀ (n : ℕ) (r : R), (π : R) ^ n * r = 0 → r = 0)
    (hRclosed : ∀ x : Localization.Away (π : R), IsIntegral R x →
      ∃ r : R, algebraMap R _ r = x) :
    (∀ (n : ℕ) (s : S), π ^ n * s = 0 → s = 0) ∧
    ∀ x : Localization.Away π, IsIntegral S x → ∃ s : S, algebraMap S _ s = x := by
  refine ⟨fun n s h => Subtype.ext (hRtors n s (by simpa using congrArg Subtype.val h)), ?_⟩
  intro x hx
  set ι' : S →+* R := S.subtype
  letI : IsLocalization.Away (ι' π) (Localization.Away (π : R)) :=
    (inferInstance : IsLocalization.Away (π : R) (Localization.Away (π : R)))
  set e : Localization.Away π →+* Localization.Away (π : R) :=
    IsLocalization.Away.map (Localization.Away π) (Localization.Away (π : R)) ι' π
  have hcomm : ∀ s : S, e (algebraMap S _ s) =
      algebraMap R (Localization.Away (π : R)) (s : R) := fun s => IsLocalization.map_eq _ s
  have hint : IsIntegral R (e x) := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map ι', hp.map ι', ?_⟩
    have : e (Polynomial.eval₂ (algebraMap S _) x p) =
        Polynomial.eval₂ ((algebraMap R _).comp ι') (e x) p := by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext s
      exact hcomm s
    rw [Polynomial.eval₂_map, ← this, hpx, map_zero]
  obtain ⟨r, hr⟩ := hRclosed (e x) hint
  obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj π x
  -- `π^n r = a` in `R`
  have hra : (π : R) ^ n * r = (a : R) := by
    have h1 : e x * e (algebraMap S _ π) ^ n = e (algebraMap S _ a) := by
      rw [← map_pow, ← map_mul, hna]
    rw [hcomm, hcomm, ← hr, ← map_pow, ← map_mul] at h1
    have h2 : algebraMap R (Localization.Away (π : R)) ((π : R) ^ n * r - a) = 0 := by
      rw [map_sub, ← h1, mul_comm, sub_self]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π : R)) _ _).1 h2
    have := hRtors m _ hm
    exact sub_eq_zero.1 this
  have hrS : r ∈ S := by
    rw [hS]
    intro i
    have hπ : σ i π = π := (hS π).1 π.2 i
    have ha : σ i a = a := (hS a).1 a.2 i
    apply sub_eq_zero.1
    apply hRtors n
    rw [mul_sub]
    nth_rewrite 1 [← hπ]
    rw [← map_pow, ← map_mul, hra, ha, sub_self]
  refine ⟨⟨r, hrS⟩, ?_⟩
  -- compare in `S[1/π]` using `π^n`
  have hinjS : Function.Injective (algebraMap S (Localization.Away π)) := by
    intro s t hst
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers π) _).1 hst
    have : π ^ m * (s - t) = 0 := by rw [mul_sub]; exact sub_eq_zero.2 hm
    exact sub_eq_zero.1 ((hRtors m _ (by simpa using congrArg Subtype.val this)) |> fun h =>
      Subtype.ext (by simpa using h))
  have hunit : IsUnit (algebraMap S (Localization.Away π) π ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit π).pow n
  apply hunit.mul_left_cancel
  rw [← map_pow, ← map_mul, mul_comm _ x, map_pow, hna]
  congr 1
  exact Subtype.ext (by simpa using hra)

end VasiuICM.IntegralBirational

/-!
## Integral closures in a ring where `π` is invertible are `π`-normal

If `π ∈ R` becomes a unit in `C`, the integral closure `B` of `R` in `C` has no `π`-torsion and is
integrally closed in `B[1/π]`. (For the normalization `𝓟` of a model in its generic fibre, this gives
the hypotheses on the target of `isIso_of_isIntegralHom`.)
-/

namespace VasiuICM.IntegralBirational

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]

theorem integralClosure_piNormal (π : R) (hπ : IsUnit (algebraMap R C π)) :
    (∀ (n : ℕ) (b : integralClosure R C),
      (algebraMap R (integralClosure R C) π) ^ n * b = 0 → b = 0) ∧
    ∀ x : Localization.Away (algebraMap R (integralClosure R C) π),
      IsIntegral (integralClosure R C) x →
        ∃ b : integralClosure R C, algebraMap _ _ b = x := by
  set B := integralClosure R C
  set p : B := algebraMap R B π
  have hp : IsUnit (algebraMap B C p) := by
    simpa [p, ← IsScalarTower.algebraMap_apply] using hπ
  refine ⟨fun n b h => ?_, fun x hx => ?_⟩
  · apply Subtype.ext
    have h' := congrArg (algebraMap B C) h
    rw [map_mul, map_pow, map_zero] at h'
    exact ((hp.pow n).mul_right_eq_zero).1 h'
  · -- the map `B[1/p] → C`
    let f : Localization.Away p →+* C := IsLocalization.Away.lift p (g := algebraMap B C) hp
    have hf : ∀ b : B, f (algebraMap B _ b) = algebraMap B C b := fun b =>
      IsLocalization.Away.lift_eq p hp b
    have hint : IsIntegral R (f x) := by
      have : IsIntegral B (f x) := by
        obtain ⟨q, hq, hqx⟩ := hx
        refine ⟨q, hq, ?_⟩
        have : f (Polynomial.eval₂ (algebraMap B _) x q) =
            Polynomial.eval₂ ((f).comp (algebraMap B _)) (f x) q := Polynomial.hom_eval₂ _ _ _ _
        rw [hqx, map_zero] at this
        have hcomp : (f).comp (algebraMap B (Localization.Away p)) = algebraMap B C :=
          RingHom.ext hf
        rw [hcomp] at this
        exact this.symm
      exact isIntegral_trans (R := R) (A := B) _ this
    refine ⟨⟨f x, hint⟩, ?_⟩
    obtain ⟨n, b, hnb⟩ := IsLocalization.Away.surj p x
    have hunit : IsUnit (algebraMap B (Localization.Away p) p ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit p).pow n
    apply hunit.mul_left_cancel
    rw [← map_pow, ← map_mul, mul_comm _ x, map_pow, hnb]
    congr 1
    apply Subtype.ext
    have := congrArg f hnb
    rw [map_mul, map_pow, hf, hf] at this
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [mul_comm]
    exact this
end VasiuICM.IntegralBirational

/-! ## Transport of `π`-normality along ring isomorphisms and choices of localization -/

namespace VasiuICM.IntegralBirational

theorem closed_of_ringEquiv {A A₂ : Type*} [CommRing A] [CommRing A₂] (e : A ≃+* A₂) (s : A)
    (h₂ : ∀ x : Localization.Away (e s), IsIntegral A₂ x → ∃ a, algebraMap A₂ _ a = x)
    (A' : Type*) [CommRing A'] [Algebra A A'] [IsLocalization.Away s A'] :
    ∀ x : A', IsIntegral A x → ∃ a, algebraMap A A' a = x := by
  have H : (Submonoid.powers s).map e.toMonoidHom = Submonoid.powers (e s) := by
    rw [Submonoid.map_powers]; rfl
  set φ : A' ≃+* Localization.Away (e s) :=
    IsLocalization.ringEquivOfRingEquiv A' (Localization.Away (e s)) e H
  have hφ : ∀ a : A, φ (algebraMap A A' a) = algebraMap A₂ _ (e a) := fun a =>
    IsLocalization.ringEquivOfRingEquiv_eq H a
  intro x hx
  have hint : IsIntegral A₂ (φ x) := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map e.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (φ : A' →+* _) (Polynomial.eval₂ (algebraMap A A') x p) =
        Polynomial.eval₂ ((φ : A' →+* _).comp (algebraMap A A')) (φ x) p :=
      Polynomial.hom_eval₂ _ _ _ _
    rw [hpx, map_zero] at this
    have hcomp : (φ : A' →+* _).comp (algebraMap A A') =
        (algebraMap A₂ (Localization.Away (e s))).comp e.toRingHom := RingHom.ext hφ
    rw [hcomp] at this
    exact this.symm
  obtain ⟨a₂, ha₂⟩ := h₂ _ hint
  refine ⟨e.symm a₂, φ.injective ?_⟩
  rw [hφ, RingEquiv.apply_symm_apply, ha₂]

end VasiuICM.IntegralBirational

/-! ## A normal domain is integrally closed in each localization `A[1/s]`, `s ≠ 0` -/

namespace VasiuICM.IntegralBirational

theorem closed_away_of_isIntegrallyClosed {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (s : A) (hs : s ≠ 0) :
    ∀ x : Localization.Away s, IsIntegral A x → ∃ a : A, algebraMap A _ a = x := by
  intro x hx
  set K := FractionRing A
  have hu : IsUnit (algebraMap A K s) :=
    IsLocalization.map_units K (⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩ : nonZeroDivisors A)
  let f : Localization.Away s →+* K := IsLocalization.Away.lift s hu
  have hf : ∀ a : A, f (algebraMap A _ a) = algebraMap A K a := fun a =>
    IsLocalization.Away.lift_eq s hu a
  have hint : IsIntegral A (f x) := by
    obtain ⟨q, hq, hqx⟩ := hx
    refine ⟨q, hq, ?_⟩
    have h1 : f (Polynomial.eval₂ (algebraMap A _) x q) =
        Polynomial.eval₂ (f.comp (algebraMap A _)) (f x) q := Polynomial.hom_eval₂ _ _ _ _
    rw [hqx, map_zero] at h1
    have hcomp : f.comp (algebraMap A (Localization.Away s)) = algebraMap A K := RingHom.ext hf
    rw [hcomp] at h1
    exact h1.symm
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, ?_⟩
  obtain ⟨n, b, hnb⟩ := IsLocalization.Away.surj s x
  have hunit : IsUnit (algebraMap A (Localization.Away s) s ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit s).pow n
  apply hunit.mul_left_cancel
  rw [← map_pow, ← map_mul, mul_comm _ x, map_pow, hnb]
  congr 1
  apply IsFractionRing.injective A K
  have := congrArg f hnb
  rw [map_mul, map_pow, hf, hf, ← ha] at this
  rw [map_mul, map_pow, ← this, mul_comm]

end VasiuICM.IntegralBirational

/-! ## Elements generically in `A` are in `A`

Let `A → B` be injective and integral, `B` without `π`-torsion, `A` integrally closed in
`A[1/π]`. If `π^m b` lies in `A` for some `m`, then `b` lies in `A`. Applied to `B^K` and the
generic Galois property (invariants of `B[1/π]` come from `A[1/π]`), it gives `A = B^K`.
-/

namespace VasiuICM.IntegralBirational

theorem mem_range_of_pow_mul_mem {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (π : A) (hinj : Function.Injective (algebraMap A B))
    (htors : ∀ (n : ℕ) (b : B), algebraMap A B π ^ n * b = 0 → b = 0)
    (hclosed : ∀ x : Localization.Away π, IsIntegral A x → ∃ a : A, algebraMap A _ a = x)
    (b : B) (m : ℕ) (a : A) (hab : algebraMap A B π ^ m * b = algebraMap A B a) :
    ∃ a₀ : A, algebraMap A B a₀ = b := by
  -- `x = a / π^m` in `A[1/π]`
  set x : Localization.Away π := IsLocalization.mk' _ a (⟨π ^ m, m, rfl⟩ : Submonoid.powers π)
  set e := Localization.awayMap (algebraMap A B) π
  have hcomm : ∀ c : A, e (algebraMap A _ c) = algebraMap B _ (algebraMap A B c) := fun c =>
    IsLocalization.map_eq _ c
  have hBinj : Function.Injective (algebraMap B (Localization.Away (algebraMap A B π))) := by
    intro y z hyz
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap A B π)) _).1 hyz
    exact sub_eq_zero.1 (htors n _ (by rw [mul_sub, hn, sub_self]))
  have he_inj : Function.Injective e := by
    rw [Localization.awayMap_injective_iff]
    intro c hc
    exact ⟨0, by rw [pow_zero, one_mul]; exact hinj (by rw [hc, map_zero])⟩
  have hunitB : IsUnit (algebraMap B (Localization.Away (algebraMap A B π)) (algebraMap A B π) ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow m
  have hx : e x = algebraMap B _ b := by
    apply hunitB.mul_left_cancel
    have h1 : algebraMap A _ π ^ m * x = algebraMap A (Localization.Away π) a := by
      rw [← map_pow]
      exact IsLocalization.mk'_spec' (Localization.Away π) a
        (⟨π ^ m, m, rfl⟩ : Submonoid.powers π)
    have h2 := congrArg e h1
    rw [map_mul, map_pow, hcomm, hcomm] at h2
    rw [h2, ← map_pow, ← map_mul, hab]
  have hint : IsIntegral A x := by
    obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p, hp, he_inj ?_⟩
    rw [map_zero]
    have h1 : e (Polynomial.eval₂ (algebraMap A _) x p) =
        Polynomial.eval₂ (e.comp (algebraMap A _)) (e x) p := Polynomial.hom_eval₂ _ _ _ _
    have hcomp : e.comp (algebraMap A (Localization.Away π)) =
        (algebraMap B (Localization.Away (algebraMap A B π))).comp (algebraMap A B) :=
      RingHom.ext hcomm
    rw [h1, hcomp, hx, ← Polynomial.hom_eval₂, hpb, map_zero]
  obtain ⟨a₀, ha₀⟩ := hclosed x hint
  refine ⟨a₀, hBinj ?_⟩
  rw [← hcomm, ha₀, hx]

end VasiuICM.IntegralBirational

/-! ## Local-to-global: a ring whose localizations at maximal ideals are normal domains -/

namespace VasiuICM.IntegralBirational

theorem closed_away_of_localizations {A : Type*} [CommRing A] (s : A)
    (hs : ∀ (n : ℕ) (a : A), s ^ n * a = 0 → a = 0)
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m)) :
    ∀ x : Localization.Away s, IsIntegral A x → ∃ a : A, algebraMap A _ a = x := by
  intro x hx
  let I : Ideal A :=
    { carrier := {r | ∃ a : A, algebraMap A (Localization.Away s) a = algebraMap A _ r * x}
      add_mem' := by
        rintro r r' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, ha, ha', map_add, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c r ⟨a, ha⟩
        exact ⟨c * a, by rw [map_mul, ha, smul_eq_mul, map_mul, mul_assoc]⟩ }
  suffices hI : I = ⊤ by
    obtain ⟨a, ha⟩ : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨a, by rw [ha, map_one, one_mul]⟩
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨hdom, hic⟩ := hloc m
  set Am := Localization.AtPrime m
  set sm := algebraMap A Am s
  have hsm : sm ≠ 0 := by
    intro h0
    rw [← map_zero (algebraMap A Am), IsLocalization.eq_iff_exists m.primeCompl] at h0
    obtain ⟨⟨u, hu⟩, hu0⟩ := h0
    have : s ^ 1 * u = 0 := by simpa [mul_comm] using hu0
    exact hu (by rw [hs 1 u this]; exact m.zero_mem)
  -- the map `A[1/s] → A_m[1/s]`
  let φ : Localization.Away s →+* Localization.Away sm := Localization.awayMap (algebraMap A Am) s
  have hφ : ∀ a : A, φ (algebraMap A _ a) = algebraMap Am _ (algebraMap A Am a) := fun a =>
    IsLocalization.map_eq _ a
  have hint : IsIntegral Am (φ x) := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map (algebraMap A Am), hp.map _, ?_⟩
    have h1 : φ (Polynomial.eval₂ (algebraMap A _) x p) =
        Polynomial.eval₂ (φ.comp (algebraMap A _)) (φ x) p := Polynomial.hom_eval₂ _ _ _ _
    rw [hpx, map_zero] at h1
    have hcomp : φ.comp (algebraMap A (Localization.Away s)) =
        (algebraMap Am (Localization.Away sm)).comp (algebraMap A Am) := RingHom.ext hφ
    rw [hcomp] at h1
    rw [Polynomial.eval₂_map]
    exact h1.symm
  obtain ⟨a', ha'⟩ := closed_away_of_isIntegrallyClosed sm hsm (φ x) hint
  obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj m.primeCompl a'
  -- `φ (t x - a) = 0`
  have hzero : φ (algebraMap A _ (t : A) * x - algebraMap A _ a) = 0 := by
    rw [map_sub, map_mul, hφ, hφ, ← ha', ← map_mul, mul_comm, ← hat, map_mul, sub_self]
  -- an element of `A[1/s]` killed in `A_m[1/s]` is killed by some `u ∉ m`
  obtain ⟨n, b, hnb⟩ := IsLocalization.Away.surj s (algebraMap A _ (t : A) * x - algebraMap A _ a)
  have hb : φ (algebraMap A _ b) = 0 := by rw [← hnb, map_mul, hzero, zero_mul]
  rw [hφ] at hb
  obtain ⟨⟨w, k, hwk⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers sm) _ _).1 hb
  change w * algebraMap A Am b = 0 at hk
  rw [← hwk] at hk
  change sm ^ k * algebraMap A Am b = 0 at hk
  rw [← map_pow, ← map_mul, IsLocalization.map_eq_zero_iff m.primeCompl] at hk
  obtain ⟨⟨u, hu⟩, hu0⟩ := hk
  -- so `u t ∈ I`
  have hut : u * t ∈ I := by
    refine ⟨u * a, ?_⟩
    have hunit : IsUnit (algebraMap A (Localization.Away s) (s ^ (k + n))) :=
      by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit s).pow (k + n)
    apply hunit.mul_left_cancel
    have hu0' : u * (s ^ k * b) = 0 := hu0
    have e1 : algebraMap A (Localization.Away s) (u * s ^ k * b) = 0 := by
      rw [show u * s ^ k * b = u * (s ^ k * b) by ring, hu0', map_zero]
    have e2 : algebraMap A (Localization.Away s) (u * s ^ k * b) =
        algebraMap A _ (u * s ^ k) * ((algebraMap A _ (t : A) * x - algebraMap A _ a) *
          algebraMap A _ s ^ n) := by
      rw [hnb, map_mul]
    rw [e2] at e1
    simp only [map_mul, map_pow, pow_add] at e1 ⊢
    linear_combination -e1
  exact (m.primeCompl.mul_mem hu t.2) (hIm hut)

end VasiuICM.IntegralBirational

/-! ## The image of `A` is the invariants of `B`

`A → B` injective and integral, `B` without `π`-torsion, `A` integrally closed in `A[1/π]`,
a group `G` acting on `B` by ring automorphisms fixing the image of `A`. If every invariant
element becomes, after multiplication by a power of `π`, an element of `A` (the generic Galois
property), then the image of `A` is exactly the invariants.
-/

namespace VasiuICM.IntegralBirational

theorem range_eq_invariants {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] {G : Type*} [Monoid G] [MulSemiringAction G B] (π : A)
    (hinj : Function.Injective (algebraMap A B))
    (htors : ∀ (n : ℕ) (b : B), algebraMap A B π ^ n * b = 0 → b = 0)
    (hclosed : ∀ x : Localization.Away π, IsIntegral A x → ∃ a : A, algebraMap A _ a = x)
    (hfix : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hgen : ∀ b : B, (∀ g : G, g • b = b) →
      ∃ (m : ℕ) (a : A), algebraMap A B π ^ m * b = algebraMap A B a) :
    Set.range (algebraMap A B) = {b | ∀ g : G, g • b = b} := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩ g
    exact hfix g a
  · intro hb
    obtain ⟨m, a, hab⟩ := hgen b hb
    exact mem_range_of_pow_mul_mem π hinj htors hclosed b m a hab

end VasiuICM.IntegralBirational
