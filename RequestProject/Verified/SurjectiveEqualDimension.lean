import Mathlib.Order.BourbakiWitt
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Surjections of equal-dimensional domains

This file formalizes the standard commutative-algebra step used in Proposition
`prop:completed-local` of `Vasiu_integral_models_streamlined.tex`: a surjection
between finite-dimensional domains of equal Krull dimension has zero kernel.
-/

open scoped nonZeroDivisors

universe uR uS uO

namespace RingHom

/-- **Standard algebra in Proposition `prop:completed-local`.**

A surjective homomorphism of domains with equal finite Krull dimension is
injective.  In the source this is the step saying that the kernel of (6.4),
being a prime ideal of height zero in a domain, vanishes.

The proof uses Mathlib's dimension drop for a surjection whose kernel contains
a non-zero-divisor.  No Noetherian hypothesis is needed for this stronger
available result. -/
theorem injective_of_surjective_of_ringKrullDim_eq
    {R : Type uR} {S : Type uS}
    [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S]
    [IsNoetherianRing R]
    (f : R →+* S)
    (hf : Function.Surjective f)
    (hfin : ringKrullDim R < ⊤)
    (hdim : ringKrullDim R = ringKrullDim S) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  have hlt : (⊥ : Ideal R) < RingHom.ker f := bot_lt_iff_ne_bot.mpr hker
  obtain ⟨r, hrker, hr0⟩ := SetLike.exists_of_lt hlt
  have hrnz : r ∈ nonZeroDivisors R := by
    simpa [mem_nonZeroDivisors_iff] using! hr0
  have hdrop := ringKrullDim_succ_le_of_surjective f hf hrnz hrker
  rw [← hdim] at hdrop
  have hbot : ringKrullDim R ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) ringKrullDim_nonneg_of_nontrivial)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← hd, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at hdrop
  have hdtop : d ≠ ⊤ := by
    simpa [← hd] using! ne_of_lt hfin
  exact (ENat.add_one_le_iff hdtop).mp hdrop |>.false

end RingHom

namespace AlgEquiv

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsDomain R] [IsDomain S]
variable [IsNoetherianRing R]

/-- **Algebra-equivalence form of Proposition `prop:completed-local`.**

A surjective `O`-algebra map between equal finite-dimensional domains is an
`O`-algebra equivalence. -/
noncomputable def ofSurjectiveOfRingKrullDimEq
    (f : R →ₐ[O] S)
    (hf : Function.Surjective f)
    (hfin : ringKrullDim R < ⊤)
    (hdim : ringKrullDim R = ringKrullDim S) :
    R ≃ₐ[O] S :=
  AlgEquiv.ofBijective f
    ⟨RingHom.injective_of_surjective_of_ringKrullDim_eq f.toRingHom hf hfin hdim, hf⟩

/-- Application formula for the algebra equivalence corresponding to (6.4) in
Proposition `prop:completed-local`. -/
@[simp] theorem ofSurjectiveOfRingKrullDimEq_apply
    (f : R →ₐ[O] S) (hf : Function.Surjective f)
    (hfin : ringKrullDim R < ⊤)
    (hdim : ringKrullDim R = ringKrullDim S) (r : R) :
    ofSurjectiveOfRingKrullDimEq f hf hfin hdim r = f r := rfl

/-- The inverse of the algebra equivalence corresponding to (6.4) sends the
image of an element back to that element. -/
@[simp] theorem ofSurjectiveOfRingKrullDimEq_symm_apply_apply
    (f : R →ₐ[O] S) (hf : Function.Surjective f)
    (hfin : ringKrullDim R < ⊤)
    (hdim : ringKrullDim R = ringKrullDim S) (r : R) :
    (ofSurjectiveOfRingKrullDimEq f hf hfin hdim).symm (f r) = r := by
  exact (ofSurjectiveOfRingKrullDimEq f hf hfin hdim).symm_apply_apply r

end AlgEquiv
