import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Hom.Instances

noncomputable section
namespace VasiuICM
universe uQ uP uQ' uP' uQ'' uP''
variable (Q : Type uQ) (P : Type uP) (Q' : Type uQ') (P' : Type uP')
  [AddCommGroup Q] [AddCommGroup P] [AddCommGroup Q'] [AddCommGroup P']
  (δ : Q →+ P) (δ' : Q' →+ P') (f : P →+ P') (fQ : Q →+ Q')
  (hc : ∀ q, f (δ q) = δ' (fQ q))

/-- The additive quotient map of a commuting differential square. -/
def additiveDifferentialCokernelMap : (P ⧸ δ.range) →+ (P' ⧸ δ'.range) :=
  QuotientAddGroup.map δ.range δ'.range f (by
    rintro x ⟨q, rfl⟩
    exact ⟨fQ q, (hc q).symm⟩)

theorem additiveDifferentialCokernelMap_mk (x : P) :
    additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc
      (QuotientAddGroup.mk' δ.range x) = QuotientAddGroup.mk' δ'.range (f x) := rfl

theorem additiveDifferentialCokernelMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc) := by
  intro y
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective δ'.range y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientAddGroup.mk' δ.range x, rfl⟩

variable (Q'' : Type uQ'') (P'' : Type uP'')
  [AddCommGroup Q''] [AddCommGroup P'']
  (δ'' : Q'' →+ P'') (g : P' →+ P'') (gQ : Q' →+ Q'')
  (hc' : ∀ q, g (δ' q) = δ'' (gQ q))

include hc' in
/-- Left injectivity in the cokernel diagram requires injectivity only of the target differential. -/
theorem additiveDifferentialCokernelMap_injective
    (hf : Function.Injective f) (hP : f.range = g.ker) (hQ : fQ.range = gQ.ker)
    (hδ'' : Function.Injective δ'') :
    Function.Injective (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc) := by
  have hz : ∀ z, additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc z = 0 → z = 0 := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      intro hx
      have hm : f x ∈ δ'.range := (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨q, hq⟩ := hm
      have hfx : g (f x) = 0 := hP.le ⟨x, rfl⟩
      have hqzero : gQ q = 0 := by
        apply hδ''
        rw [map_zero, ← hc', hq]
        exact hfx
      have hqr : q ∈ fQ.range := hQ.ge hqzero
      obtain ⟨q0, hq0⟩ := hqr
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨q0, hf ?_⟩
      rw [hc, hq0, hq]
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, hxy, sub_self]

/-- Middle exactness follows from exact ambient rows and surjectivity on the Hodge row. -/
theorem additiveDifferentialCokernelMap_range_kernel
    (hP : f.range = g.ker) (hgQ : Function.Surjective gQ) :
    (additiveDifferentialCokernelMap Q P Q' P' δ δ' f fQ hc).range =
      (additiveDifferentialCokernelMap Q' P' Q'' P'' δ' δ'' g gQ hc').ker := by
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk' δ''.range (g (f x)) = 0
      have hx : g (f x) = 0 := hP.le ⟨x, rfl⟩
      rw [hx, map_zero]
  · intro z hz
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have hx : g x ∈ δ''.range := (QuotientAddGroup.eq_zero_iff _).mp hz
      obtain ⟨q2, hq2⟩ := hx
      obtain ⟨q1, hq1⟩ := hgQ q2
      have hk : g (x - δ' q1) = 0 := by rw [map_sub, hc', hq1, hq2, sub_self]
      obtain ⟨x0, hx0⟩ := hP.ge hk
      refine ⟨QuotientAddGroup.mk' δ.range x0, ?_⟩
      change QuotientAddGroup.mk' δ'.range (f x0) = QuotientAddGroup.mk' δ'.range x
      rw [hx0, map_sub]
      have hzero : QuotientAddGroup.mk' δ'.range (δ' q1) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨q1, rfl⟩
      rw [hzero, sub_zero]

end VasiuICM
