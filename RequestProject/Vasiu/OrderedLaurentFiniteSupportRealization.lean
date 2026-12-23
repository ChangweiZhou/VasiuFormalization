import RequestProject.Vasiu.OrderedLaurentAlternatingSupport
import RequestProject.Vasiu.PartialLaurentTupleCocycleBoundary

/-! Actual ordered Laurent sections produce actual finite-support tuple
sections with canonically alternating coefficients. The support bound is the
finite union of the ORIGINAL ordered section supports. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N m : ℕ)

theorem exists_orderedLaurent_finiteSupport_realization
    (s : ∀ S : OrderedLaurentIndex N m,
      PartialLaurentRing N (tupleCoordinateSet (orderedLaurentTuple N m S)) R) :
    ∃ b : ∀ v : Fin m → Fin N, PartialLaurentRing N (tupleCoordinateSet v) R,
      (∀ S, b (orderedLaurentTuple N m S) = s S) ∧
      (∀ e v, partialLaurentCoefficient R (tupleCoordinateSet v) e (b v) =
        alternatingTupleEval (orderedLaurentAlternatingExtension R N m
          (fun S => partialLaurentCoefficient R
            (tupleCoordinateSet (orderedLaurentTuple N m S)) e (s S))) v) := by
  classical
  let a := fun (e : Fin N → ℤ) (S : OrderedLaurentIndex N m) =>
    partialLaurentCoefficient R (tupleCoordinateSet (orderedLaurentTuple N m S)) e (s S)
  let c := fun e => orderedLaurentAlternatingExtension R N m (a e)
  let T : Finset (Fin N → ℤ) := Finset.univ.biUnion (fun S : OrderedLaurentIndex N m =>
    (partialLaurentFullMap R (tupleCoordinateSet (orderedLaurentTuple N m S)) (s S)).coeff.support)
  have hfinite (e : Fin N → ℤ) (v : Fin m → Fin N)
      (hne : alternatingTupleEval (c e) v ≠ 0) : e ∈ T := by
    by_contra he
    have ha : a e = 0 := by
      funext S
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      exact he (Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,hmem⟩)
    have hc : c e = 0 := by
      simp [c,ha,orderedLaurentAlternatingExtension]
    exact hne (by simp [hc,alternatingTupleEval])
  have hsupport (e : Fin N → ℤ) : LaurentWeightSupported e (alternatingTupleEval (c e)) := by
    apply orderedLaurentAlternatingExtension_supported
    intro S hS
    apply partialLaurentCoefficient_zero_of_not_mem
    exact fun he => hS ((partialLaurentExponent_tuple_iff _ e).mp he)
  have hv (v : Fin m → Fin N) :
      ∃ p : PartialLaurentRing N (tupleCoordinateSet v) R,
        ∀ e, partialLaurentCoefficient R (tupleCoordinateSet v) e p =
          alternatingTupleEval (c e) v := by
    let t : (Fin N → ℤ) →₀ R :=
      Finsupp.onFinset T (fun e => alternatingTupleEval (c e) v) (fun e => hfinite e v)
    have ht : t ∈ Set.range (Finsupp.mapDomain
        (Subtype.val : partialLaurentExponent N (tupleCoordinateSet v) → (Fin N → ℤ))) := by
      apply (Finsupp.mem_range_mapDomain_iff Subtype.val Subtype.val_injective t).mpr
      intro e he
      change alternatingTupleEval (c e) v = 0
      apply hsupport e v
      intro ha
      exact he ⟨⟨e,(partialLaurentExponent_tuple_iff v e).mpr ha⟩,rfl⟩
    obtain ⟨p,hp⟩ := ht
    -- Mathlib v4.34: Laurent rings are a structure; build one from its coefficients.
    exact ⟨AddMonoidAlgebra.ofCoeff p,fun e => congrArg (fun z : (Fin N → ℤ) →₀ R => z e) hp⟩
  choose b hb using hv
  refine ⟨b,?_,fun e v => hb v e⟩
  intro S
  apply partialLaurent_coefficients_ext
  intro e
  rw [hb]
  exact orderedLaurentAlternatingExtension_readback R N m (a e) S

end VasiuICM
#print axioms VasiuICM.exists_orderedLaurent_finiteSupport_realization
