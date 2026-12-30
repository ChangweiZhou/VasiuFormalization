import RequestProject.Bridge.CMFrobeniusPremises
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# A Frobenius over `ℚ` fixing `E` is a Frobenius over `E`

If `σ ∈ Gal(F/E)`, viewed in `Gal(F/ℚ)`, is an arithmetic Frobenius at a prime `Q` of `F`, then
the prime `v = Q ∩ E` has residue degree one over `ℚ` (every element of its residue field is fixed
by `y ↦ y^p`), and `σ` is also an arithmetic Frobenius at `Q` over `E`. This lets Chebotarev over
`ℚ` choose the prime of the CM main theorem at one Frobenius.
-/

set_option backward.isDefEq.respectTransparency true

open IsDedekindDomain NumberField Polynomial
open scoped WithZero AdicCompletionExtension

namespace VasiuICM.TauCetiBridge.ChebotarevFrob

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

/-- **A finite field all of whose elements are fixed by `y ↦ y^q` has at most `q` elements.** -/
theorem card_le_of_forall_pow_eq {k : Type*} [Field k] [Finite k] {q : ℕ} (hq : 1 < q)
    (h : ∀ y : k, y ^ q = y) : Nat.card k ≤ q := by
  classical
  let _ := Fintype.ofFinite k
  set f : k[X] := X ^ q - X
  have hdeg : f.natDegree = q := by
    simp only [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  calc Finset.univ.card ≤ f.roots.toFinset.card :=
        Finset.card_le_card fun y _ ↦ by
          rw [Multiset.mem_toFinset, mem_roots hf0]
          simp [f, h y]
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ = q := hdeg

/-- **In characteristic `p`, a solution of `y^p = y` is a natural number.** -/
theorem exists_natCast_eq_of_pow_eq {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {y : k} (hy : y ^ p = y) : ∃ n : ℕ, (n : k) = y := by
  classical
  by_contra hne
  push Not at hne
  set f : k[X] := X ^ p - X
  have hp1 : 1 < p := hp.out.one_lt
  have hdeg : f.natDegree = p := by
    simp only [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  let g : ZMod p →+* k := ZMod.castHom dvd_rfl k
  have hg : Function.Injective g := (ZMod.castHom_injective k)
  have hroot : ∀ z ∈ insert y (Finset.univ.image g), z ∈ f.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hf0]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simp [f, hy]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
      simp [f, ← map_pow, ZMod.pow_card]
  have hy' : y ∉ Finset.univ.image g := by
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
    exact hne a.val (by simp [g])
  have hcard := Finset.card_le_card hroot
  rw [Finset.card_insert_of_notMem hy', Finset.card_image_of_injective _ hg, Finset.card_univ,
    ZMod.card] at hcard
  have := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
  omega

variable {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

/-- **A Frobenius over `ℚ` that fixes `E` is a Frobenius over `E`, at a prime of degree one.** -/
theorem card_eq_and_isArithFrobAt (σ : F ≃ₐ[E] F) (Q : Ideal (𝒪N F)) [Q.IsMaximal] (hQ : Q ≠ ⊥)
    (hfr : IsArithFrobAt (𝒪N ℚ) (σ.restrictScalars ℚ) Q) :
    Nat.card (𝒪N E ⧸ Q.under (𝒪N E)) = Nat.card (𝒪N ℚ ⧸ Q.under (𝒪N ℚ)) ∧
      IsArithFrobAt (𝒪N E) σ Q := by
  set q := Nat.card (𝒪N ℚ ⧸ Q.under (𝒪N ℚ))
  set P := Q.under (𝒪N E)
  have hPmax : P.IsMaximal := Ideal.IsMaximal.under (𝒪N E) Q
  have hP0 : P ≠ ⊥ := Ideal.under_ne_bot (𝒪N E) hQ
  have hQ0 : Q.under (𝒪N ℚ) ≠ ⊥ := Ideal.under_ne_bot (𝒪N ℚ) hQ
  have : (Q.under (𝒪N ℚ)).IsMaximal := Ideal.IsMaximal.under (𝒪N ℚ) Q
  let _ : Field (𝒪N E ⧸ P) := Ideal.Quotient.field P
  let _ : Field (𝒪N ℚ ⧸ Q.under (𝒪N ℚ)) := Ideal.Quotient.field _
  have hfinP : Finite (𝒪N E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  have hfinq : Finite (𝒪N ℚ ⧸ Q.under (𝒪N ℚ)) := Ideal.finiteQuotientOfFreeOfNeBot _ hQ0
  have hq1 : 1 < q := Finite.one_lt_card
  -- every element of the residue field of `E` is fixed by `y ↦ y^q`
  have hpow : ∀ y : 𝒪N E ⧸ P, y ^ q = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := hfr (algebraMap (𝒪N E) (𝒪N F) x)
    have hσx : MulSemiringAction.toAlgHom (𝒪N ℚ) (𝒪N F) (σ.restrictScalars ℚ)
        (algebraMap (𝒪N E) (𝒪N F) x) = algebraMap (𝒪N E) (𝒪N F) x := by
      apply RingOfIntegers.ext
      change (σ (algebraMap E F (x : E)) : F) = _
      rw [AlgEquiv.commutes]; rfl
    rw [hσx, ← map_pow, ← map_sub] at h
    have h' : x - x ^ q ∈ P := h
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h'
  have hle := card_le_of_forall_pow_eq hq1 hpow
  -- the residue field of `ℚ` embeds
  have hcomap : P.comap (algebraMap (𝒪N ℚ) (𝒪N E)) = Q.under (𝒪N ℚ) := Ideal.under_under Q
  have hge : q ≤ Nat.card (𝒪N E ⧸ P) := by
    let g := Ideal.quotientMap P (algebraMap (𝒪N ℚ) (𝒪N E)) hcomap.symm.le
    have hg : Function.Injective g :=
      Ideal.quotientMap_injective' (le_of_eq hcomap)
    exact Nat.card_le_card_of_injective g hg
  have hcard : Nat.card (𝒪N E ⧸ P) = q := le_antisymm hle hge
  refine ⟨hcard, fun x ↦ ?_⟩
  have h := hfr x
  change _ - x ^ Nat.card (𝒪N E ⧸ P) ∈ Q
  rw [hcard]
  exact h

section Chebotarev

variable {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]

/-- **Chebotarev: every element of `Gal(F/ℚ)` is an arithmetic Frobenius at a prime of `F` over a
rational prime outside any finite set**, unramified in `F`. -/
theorem exists_isArithFrobAt (σ : F ≃ₐ[ℚ] F) (B : Set (HeightOneSpectrum (𝒪N ℚ)))
    (hB : B.Finite) :
    ∃ 𝔭 : HeightOneSpectrum (𝒪N ℚ), 𝔭 ∉ B ∧
      (∀ (Q : Ideal (𝒪N F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝒪N ℚ) Q) ∧
      ∃ Q : 𝔭.asIdeal.primesOver (𝒪N F), IsArithFrobAt (𝒪N ℚ) σ Q.val := by
  have hd := Chebotarev.hasNaturalDensity_frobeniusPrimeSet (K := ℚ) (L := F)
    (ConjClasses.mk σ)
  have hne : (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card (F ≃ₐ[ℚ] F) ≠ 0 := by
    have : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
    exact div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨𝔭, h𝔭, h𝔭B⟩ := ((hd.infinite hne).sdiff hB).nonempty
  obtain ⟨hur, -⟩ := Chebotarev.mem_frobeniusPrimeSet_iff.mp h𝔭
  exact ⟨𝔭, h𝔭B, hur, Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭⟩

/-- The rational primes whose norm lies in a finite set form a finite set. -/
theorem finite_setOf_absNorm_mem (S : Set ℕ) (hS : S.Finite) :
    {𝔭 : HeightOneSpectrum (𝒪N ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S}.Finite :=
  hS.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn

end Chebotarev

section Local

variable {F : Type*} [Field F] [NumberField F] (w : HeightOneSpectrum (𝒪N F))

theorem valuation_algebraMap_le_one_iff (x : F) :
    ValuativeRel.valuation (w.adicCompletion F) (algebraMap F (w.adicCompletion F) x) ≤ 1 ↔
      w.valuation F x ≤ 1 := by
  rw [(ValuativeRel.isEquiv (ValuativeRel.valuation (w.adicCompletion F))
    (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰)).le_one_iff_le_one]
  simp only [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem valuation_algebraMap_eq_one_iff (x : F) :
    ValuativeRel.valuation (w.adicCompletion F) (algebraMap F (w.adicCompletion F) x) = 1 ↔
      w.valuation F x = 1 := by
  rw [(ValuativeRel.isEquiv (ValuativeRel.valuation (w.adicCompletion F))
    (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰)).eq_one_iff_eq_one]
  simp only [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- Outside the supports of `x` and `x⁻¹`, a nonzero `x` has valuation one. -/
theorem valuation_eq_one_of_notMem_support {x : F} (hx : x ≠ 0)
    (h₁ : w ∉ HeightOneSpectrum.Support (𝒪N F) x) (h₂ : w ∉ HeightOneSpectrum.Support (𝒪N F) x⁻¹) :
    w.valuation F x = 1 := by
  have h₁' : w.valuation F x ≤ 1 := not_lt.1 h₁
  have h₂' : (w.valuation F x)⁻¹ ≤ 1 := by
    have : ¬ 1 < w.valuation F x⁻¹ := h₂
    rwa [not_lt, map_inv₀] at this
  have hpos : 0 < w.valuation F x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  exact le_antisymm h₁' ((inv_le_one₀ hpos).1 h₂')

end Local

section Unramified

variable {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

/-- **A prime of `F` unramified over `ℚ` gives an unramified completion over `E`.** -/
theorem isUnramified_adicCompletion_of_rat (v : HeightOneSpectrum (𝒪N E))
    (w : HeightOneSpectrum (𝒪N F)) [w.asIdeal.LiesOver v.asIdeal]
    (hur : Algebra.IsUnramifiedAt (𝒪N ℚ) w.asIdeal) :
    TauCeti.IsUnramified (v.adicCompletion E) (w.adicCompletion F) := by
  rw [HeightOneSpectrum.isUnramified_adicCompletion_iff]
  have : Algebra.IsUnramifiedAt (𝒪N E) w.asIdeal :=
    Algebra.FormallyUnramified.of_restrictScalars (𝒪N ℚ) (𝒪N E) _
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end Unramified

end VasiuICM.TauCetiBridge.ChebotarevFrob
