import RequestProject.Vasiu.PartialLaurentShiftedWeightExact

/-! The range on an actual Laurent fixed-weight piece is exactly the
fixed-weight part of the SAME full localized matrix range. This supplies
homogeneous preimages, not a filtration or completion comparison. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentShiftedMatrixDegree_mem_range_iff
    (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (y : partialLaurentShiftedWeight N J R e n) :
    y ∈ LinearMap.range (partialLaurentShiftedMatrixDegreeMap N J R d e f hf n) ↔
      (y : κ → PartialLaurentRing N J R) ∈ LinearMap.range
        (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) f) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,hx⟩
    let z := DirectSum.decompose
      (shiftedFreePiece (partialLaurentWeightComponent N J R) d) x n
    refine ⟨⟨z,z.property⟩,?_⟩
    apply Subtype.ext
    change finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
      (PartialLaurentRing N J R) f z = (y : κ → PartialLaurentRing N J R)
    calc
      _ = (DirectSum.decompose
          (shiftedFreePiece (partialLaurentWeightComponent N J R) e)
          (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
            (PartialLaurentRing N J R) f x) n : κ → PartialLaurentRing N J R) :=
        homogeneousMap_decompose
          (shiftedFreePiece (partialLaurentWeightComponent N J R) d)
          (shiftedFreePiece (partialLaurentWeightComponent N J R) e)
          (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
            (PartialLaurentRing N J R) f).toAddMonoidHom
          (partialLaurentFiniteMatrix_homogeneous N J R d e f hf) n x
      _ = (DirectSum.decompose
          (shiftedFreePiece (partialLaurentWeightComponent N J R) e)
          (y : κ → PartialLaurentRing N J R) n : κ → PartialLaurentRing N J R) :=
        congrArg (fun t => (DirectSum.decompose
          (shiftedFreePiece (partialLaurentWeightComponent N J R) e) t n :
            κ → PartialLaurentRing N J R)) hx
      _ = (y : κ → PartialLaurentRing N J R) :=
        DirectSum.decompose_of_mem_same
          (shiftedFreePiece (partialLaurentWeightComponent N J R) e) y.property

end VasiuICM
#print axioms VasiuICM.partialLaurentShiftedMatrixDegree_mem_range_iff
