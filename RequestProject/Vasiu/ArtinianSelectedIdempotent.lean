import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents

/-! Select one actual maximal fibre by an idempotent in a commutative Artinian
ring. Nilpotents are retained: the residue indicator is lifted through the
nilradical, not used as a replacement for the original ring. -/
noncomputable section
universe u
namespace VasiuICM

theorem artinian_exists_selected_idempotent
    (Q : Type u) [CommRing Q] [IsArtinianRing Q] (q : MaximalSpectrum Q) :
    ∃ e : Q, IsIdempotentElem e ∧
      Ideal.Quotient.mk q.asIdeal e = 1 ∧
      ∀ p : MaximalSpectrum Q, p ≠ q → Ideal.Quotient.mk p.asIdeal e = 0 := by
  classical
  let E := IsArtinianRing.quotNilradicalEquivPi Q
  let f : Q →+* (∀ p : MaximalSpectrum Q, Q ⧸ p.asIdeal) :=
    E.toRingHom.comp (Ideal.Quotient.mk (nilradical Q))
  have hf (x : Q) (p : MaximalSpectrum Q) : f x p = Ideal.Quotient.mk p.asIdeal x := rfl
  have hsurj : Function.Surjective f :=
    E.surjective.comp (Ideal.Quotient.mk_surjective)
  have hker : ∀ x ∈ RingHom.ker f, IsNilpotent x := by
    intro x hx
    have hx' : E (Ideal.Quotient.mk (nilradical Q) x) = E 0 := by
      simpa only [map_zero] using! (show f x = 0 from hx)
    have hz : Ideal.Quotient.mk (nilradical Q) x = 0 := E.injective hx'
    exact mem_nilradical.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  let ε : ∀ p : MaximalSpectrum Q, Q ⧸ p.asIdeal := fun p => if p = q then 1 else 0
  have hε : IsIdempotentElem ε := by
    change ε * ε = ε
    funext p
    by_cases hp : p = q <;> simp [ε,hp]
  have hmem : ε ∈ f.range := by
    obtain ⟨x,hx⟩ := hsurj ε
    exact ⟨x,hx⟩
  obtain ⟨e,⟨he,heε⟩,_⟩ :=
    existsUnique_isIdempotentElem_eq_of_ker_isNilpotent f hker ε hmem hε
  refine ⟨e,he,?_,?_⟩
  · have h := congrFun heε q
    simpa only [hf,ε,if_pos rfl] using! h
  · intro p hp
    have h := congrFun heε p
    simpa only [hf,ε,if_neg hp] using! h
end VasiuICM
#print axioms VasiuICM.artinian_exists_selected_idempotent
