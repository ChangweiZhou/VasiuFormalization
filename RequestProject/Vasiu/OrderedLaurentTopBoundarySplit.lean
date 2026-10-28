import RequestProject.Vasiu.ProjectiveFormalFreeTopExtraction

/-! The actual top quotient has its explicit negative-generator section.
Consequently the literal boundary range is an R-linear direct summand of
the top Laurent term. The augmented N=1 quotient is not identified with H0. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (m : ℕ) (n : ℤ)

abbrev orderedLaurentTopBoundary :=
  LinearMap.range (orderedLaurentWeightDifferential R (m+1) m n)

abbrev OrderedLaurentTopQuotient :=
  OrderedLaurentWeightTerm R (m+1) (m+1) n ⧸ orderedLaurentTopBoundary R m n

def orderedLaurentTopQuotientSection : OrderedLaurentTopQuotient R m n →ₗ[R]
    OrderedLaurentWeightTerm R (m+1) (m+1) n :=
  (orderedLaurentTopGenerator R m n).comp (orderedLaurentTopQuotientEquiv R m n).symm.toLinearMap

@[simp] theorem orderedLaurentTopQuotientSection_mkQ (x : OrderedLaurentTopQuotient R m n) :
    (orderedLaurentTopBoundary R m n).mkQ (orderedLaurentTopQuotientSection R m n x) = x := by
  change (orderedLaurentTopQuotientEquiv R m n) ((orderedLaurentTopQuotientEquiv R m n).symm x) = x
  exact (orderedLaurentTopQuotientEquiv R m n).apply_symm_apply x

def orderedLaurentTopBoundaryRetraction :
    OrderedLaurentWeightTerm R (m+1) (m+1) n →ₗ[R] orderedLaurentTopBoundary R m n :=
  LinearMap.codRestrict (orderedLaurentTopBoundary R m n)
    (LinearMap.id - (orderedLaurentTopQuotientSection R m n).comp
      (orderedLaurentTopBoundary R m n).mkQ) (by
        intro x
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change (orderedLaurentTopBoundary R m n).mkQ
          (x - orderedLaurentTopQuotientSection R m n ((orderedLaurentTopBoundary R m n).mkQ x)) = 0
        rw [map_sub, orderedLaurentTopQuotientSection_mkQ, sub_self])

@[simp] theorem orderedLaurentTopBoundaryRetraction_subtype (x : orderedLaurentTopBoundary R m n) :
    orderedLaurentTopBoundaryRetraction R m n x.val = x := by
  apply Subtype.ext
  change x.val - orderedLaurentTopQuotientSection R m n ((orderedLaurentTopBoundary R m n).mkQ x.val) = x.val
  have hx : (orderedLaurentTopBoundary R m n).mkQ x.val = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr x.property
  rw [hx, map_zero, sub_zero]

theorem orderedLaurentTopBoundary_uniform_strict (I : Ideal R) :
    ∀ b (x : orderedLaurentTopBoundary R m n),
      x.val ∈ I ^ (0+b) • (⊤ : Submodule R (OrderedLaurentWeightTerm R (m+1) (m+1) n)) →
      x ∈ I ^ b • (⊤ : Submodule R (orderedLaurentTopBoundary R m n)) := by
  intro b x hx
  rw [← orderedLaurentTopBoundaryRetraction_subtype R m n x]
  simp only [zero_add] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y hy
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

end VasiuICM
#print axioms VasiuICM.orderedLaurentTopQuotientSection
#print axioms VasiuICM.orderedLaurentTopBoundary_uniform_strict
