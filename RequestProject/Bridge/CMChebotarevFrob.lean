import RequestProject.Bridge.CMFrobeniusPremises

/-!
# A Frobenius over `ℚ` fixing `E` is a Frobenius over `E`

If `σ ∈ Gal(F/E)`, viewed in `Gal(F/ℚ)`, is an arithmetic Frobenius at a prime `Q` of `F`, then
the prime `v = Q ∩ E` has residue degree one over `ℚ` (every element of its residue field is fixed
by `y ↦ y^p`), and `σ` is also an arithmetic Frobenius at `Q` over `E`. This lets Chebotarev over
`ℚ` choose the prime of the CM main theorem at one Frobenius.
-/

set_option backward.isDefEq.respectTransparency true

open IsDedekindDomain NumberField Polynomial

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

end VasiuICM.TauCetiBridge.ChebotarevFrob
