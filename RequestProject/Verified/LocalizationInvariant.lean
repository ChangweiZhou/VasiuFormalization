import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Ring.Action.End
import Mathlib.RingTheory.Invariant.Defs
import Mathlib.RingTheory.Localization.Defs

/-!
# Localization of a finite invariant extension (new-prompt §11)

For a finite group `Q` acting on a commutative ring `B` by `A`-algebra
automorphisms with `A = B^Q` (`Algebra.IsInvariant A B Q`), and a multiplicative
subset `M ⊆ A`, the `Q`-action lifts to any localization `SB` of `B` at the image
`Algebra.algebraMapSubmonoid B M`, fixing the localization `A_M` of `A` at `M`.

When `B` is a domain and the localizing set consists of non-zero-divisors (so
`B → SB` is injective — the case of localizing at a prime of a domain), the
fixed subring is exactly `A_M`:

```
(M⁻¹B)^Q = M⁻¹(B^Q) = M⁻¹A.
```

This is the localized form of the fixed-field theorem
`VasiuICM.Verified.isInvariant_fractionRing`; it is the standard commutative-
algebra input for the local decomposition of a finite invariant extension, and is
not available off the shelf in Mathlib (only prime-orbit transitivity,
`Algebra.IsInvariant.exists_smul_of_under_eq`, is).

Main declarations:

* `VasiuICM.Verified.locAut` — the ring automorphism of `SB` induced by `q ∈ Q`.
* `VasiuICM.Verified.locAutHom` — the monoid hom `Q →* RingAut SB`.
* `VasiuICM.Verified.locMulSemiringAction` — the induced `MulSemiringAction Q SB`.
* `VasiuICM.Verified.loc_smul_algebraMap` — the lifted action extends the action
  on `B`.
* `VasiuICM.Verified.isInvariant_localization` — the localized fixed-ring theorem
  `(M⁻¹B)^Q = M⁻¹A`.
-/

namespace VasiuICM.Verified

section GenericLocalization

open scoped Pointwise

variable (A B Q : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group Q] [MulSemiringAction Q B] [SMulCommClass Q A B]
variable (M : Submonoid A)
variable (SB : Type*) [CommRing SB] [Algebra B SB]
  [IsLocalization (Algebra.algebraMapSubmonoid B M) SB]

/-- The automorphism `MulSemiringAction.toRingAut Q B q` fixes the image
submonoid `Algebra.algebraMapSubmonoid B M` (image of `M ⊆ A`), because `Q` fixes
the image of `A` in `B`. -/
theorem invariantSubmonoid_map (q : Q) :
    Submonoid.map (MulSemiringAction.toRingAut Q B q).toMonoidHom
      (Algebra.algebraMapSubmonoid B M) = Algebra.algebraMapSubmonoid B M := by
  ext x
  simp only [Submonoid.mem_map, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by
      simp [MulSemiringAction.toRingAut, Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨algebraMap A B a, ⟨a, ha, rfl⟩, ?_⟩
    simp [MulSemiringAction.toRingAut, Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- **The ring automorphism of the localization induced by `q ∈ Q`** (new-prompt
§11).  The localization of `MulSemiringAction.toRingAut Q B q`, using that it
fixes the localizing submonoid. -/
noncomputable def locAut (q : Q) : SB ≃+* SB :=
  IsLocalization.ringEquivOfRingEquiv (M := Algebra.algebraMapSubmonoid B M) SB SB
    (MulSemiringAction.toRingAut Q B q) (invariantSubmonoid_map A B Q M q)

/-- `locAut` extends the action of `q` on `B`: it sends the image of `b ∈ B` to
the image of `q • b`. -/
theorem locAut_algebraMap (q : Q) (b : B) :
    locAut A B Q M SB q (algebraMap B SB b) = algebraMap B SB (q • b) := by
  unfold locAut
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

include M in
/-- Two ring homs out of the localization `SB` agree once they agree on the image
of `B`. -/
theorem locHom_ext (e₁ e₂ : SB →+* SB)
    (h : ∀ b : B, e₁ (algebraMap B SB b) = e₂ (algebraMap B SB b)) : e₁ = e₂ :=
  IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid B M) (RingHom.ext h)

/-- **The monoid hom `Q →* RingAut SB`** (new-prompt §11).  Assembles the
`locAut q` into a group action, using that a ring hom out of `SB` is determined by
its values on the image of `B`. -/
noncomputable def locAutHom : Q →* RingAut SB where
  toFun q := locAut A B Q M SB q
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply locHom_ext A B M SB
    intro b; simp [locAut_algebraMap]
  map_mul' q p := by
    apply RingEquiv.toRingHom_injective
    apply locHom_ext A B M SB
    intro b
    show locAut A B Q M SB (q * p) (algebraMap B SB b)
        = (locAut A B Q M SB q).toRingHom ((locAut A B Q M SB p) (algebraMap B SB b))
    rw [locAut_algebraMap, locAut_algebraMap]
    show _ = locAut A B Q M SB q (algebraMap B SB (p • b))
    rw [locAut_algebraMap, mul_smul]

/-- **The induced `Q`-action on the localization `SB`** (new-prompt §11). -/
noncomputable def locMulSemiringAction : MulSemiringAction Q SB :=
  MulSemiringAction.compHom _ (locAutHom A B Q M SB)

/-- The lifted action extends the action on `B`: `q • (algebraMap B SB b) =
algebraMap B SB (q • b)`. -/
theorem loc_smul_algebraMap (q : Q) (b : B) :
    letI := locMulSemiringAction A B Q M SB
    q • (algebraMap B SB b) = algebraMap B SB (q • b) := by
  letI := locMulSemiringAction A B Q M SB
  exact locAut_algebraMap A B Q M SB q b

end GenericLocalization

section MainTheorem

open scoped Pointwise

variable (A B Q : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group Q] [MulSemiringAction Q B] [SMulCommClass Q A B]
variable (M : Submonoid A)

/-
**The localized fixed-ring theorem** `(M⁻¹B)^Q = M⁻¹A` (new-prompt §11).

Let `Q` be a finite group acting on the domain `B` by `A`-algebra automorphisms
with `A = B^Q` (`Algebra.IsInvariant A B Q`), and `M ⊆ A` a multiplicative subset
whose image in `B` consists of non-zero-divisors.  Then, for the induced
`Q`-action on the localization `SB = M⁻¹B`, the fixed subring is exactly the
localization `SA = M⁻¹A`, i.e. `Algebra.IsInvariant SA SB Q`.

This is the localized analogue of `isInvariant_fractionRing`: the same
denominator/orbit-norm argument works once `B → SB` is injective (guaranteed by
`hM`).
-/
theorem isInvariant_localization
    [Finite Q] [IsDomain B] [Algebra.IsInvariant A B Q]
    (SA SB : Type*) [CommRing SA] [CommRing SB]
    [Algebra A SA] [Algebra B SB] [Algebra A SB] [Algebra SA SB]
    [IsScalarTower A SA SB] [IsScalarTower A B SB]
    [IsLocalization M SA] [IsLocalization (Algebra.algebraMapSubmonoid B M) SB]
    (hM : Algebra.algebraMapSubmonoid B M ≤ nonZeroDivisors B) :
    letI := locMulSemiringAction A B Q M SB
    Algebra.IsInvariant SA SB Q := by
  -- Let's first set up the necessary instances and hypotheses.
  letI := locMulSemiringAction A B Q M SB;
  -- Let's take any $y \in SB$ that is fixed by the action of $Q$. We need to show that $y$ is in the image of the algebra map from $SA$ to $SB$.
  have h_fixed : ∀ y : SB, (∀ q : Q, q • y = y) → ∃ x : SA, algebraMap SA SB x = y := by
    intro y hy
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B M) y
    obtain ⟨m, hmM, hms⟩ : ∃ m : A, m ∈ M ∧ algebraMap A B m = s := by
      exact s.2
    have h_inv : ∀ q : Q, q • (algebraMap B SB b) = algebraMap B SB b := by
      have h_inv_s : ∀ q : Q, q • (algebraMap B SB s) = algebraMap B SB s := by
        simp +decide [ ← hms, loc_smul_algebraMap ];
      intro q
      have h_eq : q • (y * algebraMap B SB s) = y * algebraMap B SB s := by
        rw [smul_mul', hy, h_inv_s]
      rw [← hbs, h_eq]
    have h_inv_b : ∀ q : Q, q • b = b := by
      intro q
      have h_eq : algebraMap B SB (q • b) = algebraMap B SB b := by
        convert h_inv q using 1;
        convert loc_smul_algebraMap A B Q M SB q b |> Eq.symm using 1
      have h_inj : Function.Injective (algebraMap B SB) := by
        apply IsLocalization.injective SB hM
      exact h_inj h_eq
    obtain ⟨a, ha⟩ : ∃ a : A, algebraMap A B a = b := by
      cases ‹Algebra.IsInvariant A B Q› ; aesop ( simp_config := { singlePass := true } ) ;
    use IsLocalization.mk' SA a ⟨m, hmM⟩
    have h_eq : algebraMap SA SB (IsLocalization.mk' SA a ⟨m, hmM⟩) * algebraMap B SB s = y * algebraMap B SB s := by
      rw [ ← hms, ← IsScalarTower.algebraMap_apply ];
      convert hbs using 1;
      · convert congr_arg ( algebraMap SA SB ) ( IsLocalization.mk'_spec SA a ⟨ m, hmM ⟩ ) using 1;
        · simp +decide [ IsScalarTower.algebraMap_apply A SA SB ];
          rw [ ← map_mul, IsLocalization.mk'_spec ];
        · convert hbs using 1;
          simp +decide [ ← ha, ← IsScalarTower.algebraMap_apply ];
      · convert hbs using 1;
        rw [ ← hms, ← IsScalarTower.algebraMap_apply ]
    have h_unit : IsUnit (algebraMap B SB s) := by
      convert IsLocalization.map_units SB s using 1
    exact (by
    exact h_unit.mul_left_inj.mp h_eq);
  refine' ⟨ fun y hy => _ ⟩;
  exact h_fixed y hy

end MainTheorem

end VasiuICM.Verified