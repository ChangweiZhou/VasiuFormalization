/-
Backport of `Localization.AtPrime.algebraOfLiesOver` and `Localization.AtPrime.IsLiesOverAlgebra`
from `Mathlib.RingTheory.Localization.AtPrime.Basic` at
`leanprover-community/mathlib4` revision `db584cd6d46c92f209a44c0f1c829460d327499d`
(the Mathlib pinned by Anthropic's `fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`), Apache-2.0.
The pinned Mathlib of this project (v4.28.0) does not have them, and the ported FLT polynomial
ascent closure is written in terms of them.  The declarations are copied verbatim; only the
`@[instance_reducible]` attribute and the deprecated alias of the upstream text are dropped.
-/
import Mathlib

/-!
# Localization at a prime lying over a prime (backport)
-/

namespace Localization.AtPrime

section

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- If `P` lies over `p`, then `Localization.AtPrime P` is an algebra over
`Localization.AtPrime p`.  This is not an instance for performance reasons and to avoid diamonds
in the situation where the top ring is already an algebra over `Localization.AtPrime p`. -/
noncomputable def algebraOfLiesOver
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
  (Localization.localRingHom p P (algebraMap A B) Ideal.LiesOver.over).toAlgebra

/-- A predicate expressing that `Localization.AtPrime P` is an algebra over
`Localization.AtPrime p` in the natural way when `P` lies over `p`. -/
class IsLiesOverAlgebra (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)] : Prop where
  algebraMap_eq : algebraMap (Localization.AtPrime p) (Localization.AtPrime P) =
    Localization.localRingHom p P (algebraMap A B) Ideal.LiesOver.over

instance (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    letI := algebraOfLiesOver p P; IsLiesOverAlgebra p P :=
  letI := algebraOfLiesOver p P; ⟨rfl⟩

instance (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)] [IsLiesOverAlgebra p P] :
    IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P) :=
  .of_algebraMap_eq <| by
    simp [IsScalarTower.algebraMap_apply R A (Localization.AtPrime p),
      Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply R B (Localization.AtPrime P),
      IsScalarTower.algebraMap_apply R A B, IsLiesOverAlgebra.algebraMap_eq]

end

end Localization.AtPrime

/-- The image of the prime complement of the contracted prime under a ring isomorphism is the
prime complement (the upstream `RingEquiv.map_primeCompl_comap_eq`). -/
theorem RingEquiv.map_primeCompl_comap_eq {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (p : Ideal B) [p.IsPrime] [(p.comap e).IsPrime] :
    Submonoid.map (e : A →+* B) (p.comap e).primeCompl = p.primeCompl := by
  ext x
  simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨e.symm x, by simpa using! hx, by simp⟩

/-!
## Localization of a quotient

Backport of `IsLocalization.of_surjective` (renamed `of_surjective_of_ker_le`, since the pinned
Mathlib already has a different `IsLocalization.of_surjective`) and of the instance
`IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M) (S ⧸ I.map (algebraMap R S))` from
`Mathlib.RingTheory.Localization.Ideal` at the same upstream revision; both are copied verbatim.
-/

namespace IsLocalization

variable {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
  [IsLocalization M S]

lemma of_surjective_of_ker_le {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R' S']
    (f : R →+* R') (hf : Function.Surjective f) (g : S →+* S') (hg : Function.Surjective g)
    (H : g.comp (algebraMap R S) = (algebraMap _ _).comp f)
    (H' : RingHom.ker g ≤ (RingHom.ker f).map (algebraMap R S)) : IsLocalization (M.map f) S' where
  map_units := by
    rintro ⟨_, y, hy, rfl⟩
    simpa only [← RingHom.comp_apply, H] using! (IsLocalization.map_units S ⟨y, hy⟩).map g
  surj := by
    intro z
    obtain ⟨z, rfl⟩ := hg z
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj M z
    refine ⟨⟨f r, _, s.1, s.2, rfl⟩, ?_⟩
    simpa only [map_mul, ← RingHom.comp_apply, H] using! DFunLike.congr_arg g e
  exists_of_eq := by
    intro x y e
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← RingHom.comp_apply, ← H, RingHom.comp_apply,
      ← IsLocalization.mk'_one (M := M)] at e
    obtain ⟨r, hr, hr'⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff M _ _ _ _).mp (H' e)
    exact ⟨⟨_, r, hr, rfl⟩, by simpa [sub_eq_zero, mul_sub] using! hr'⟩

instance (I : Ideal R) :
    IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M) (S ⧸ I.map (algebraMap R S)) :=
  of_surjective_of_ker_le M S (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I.map (algebraMap R S))) Ideal.Quotient.mk_surjective rfl (by simp)

end IsLocalization
