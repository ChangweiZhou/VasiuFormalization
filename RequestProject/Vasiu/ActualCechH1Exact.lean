import RequestProject.Vasiu.ActualCechH0Kernel
import RequestProject.Vasiu.AffineH1CechCriterion
import RequestProject.Vasiu.AffineH1ModuleAbSheaf

/-! Literal base-linear degree-one Cech
complex and genuine exactness at C1 from actual cocycle coboundaries.
No surjectivity of d0 onto all C1 is asserted. CechH1Trivial uses b_j-b_i,
whereas the existing d0 uses b_i-b_j, so the producer uses the cochain -b. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ActualCech
open ArithCoh.SheafCoh ArithCoh.Curves
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens)

/-- Actual triple-overlap sections with the literal structure-map scalar action. -/
abbrev C2 := (ijk : ι × ι × ι) →
  baseSections p M ((U ijk.1 ⊓ U ijk.2.1) ⊓ U ijk.2.2)

/-- The actual cocycle differential: z_ij + z_jk - z_ik after restriction. -/
def differentialOne : C1 p M U →ₗ[Γ(S,⊤)] C2 p M U :=
  LinearMap.pi fun ijk =>
    (restrict p M (triple_le₁₂ U ijk.1 ijk.2.1 ijk.2.2)).comp
      (LinearMap.proj (ijk.1,ijk.2.1)) +
    (restrict p M (triple_le₂₃ U ijk.1 ijk.2.1 ijk.2.2)).comp
      (LinearMap.proj (ijk.2.1,ijk.2.2)) -
    (restrict p M (triple_le₁₃ U ijk.1 ijk.2.1 ijk.2.2)).comp
      (LinearMap.proj (ijk.1,ijk.2.2))

/-- Restrictions make d1d0 literally zero. -/
theorem differentialOne_differential (s : C0 p M U) :
    differentialOne p M U (differential p M U s) = 0 := by
  funext ijk
  let i := ijk.1
  let j := ijk.2.1
  let k := ijk.2.2
  change M.presheaf.map (homOfLE (triple_le₁₂ U i j k)).op
      (M.presheaf.map (homOfLE inf_le_left).op (s i) -
        M.presheaf.map (homOfLE inf_le_right).op (s j)) +
    M.presheaf.map (homOfLE (triple_le₂₃ U i j k)).op
      (M.presheaf.map (homOfLE inf_le_left).op (s j) -
        M.presheaf.map (homOfLE inf_le_right).op (s k)) -
    M.presheaf.map (homOfLE (triple_le₁₃ U i j k)).op
      (M.presheaf.map (homOfLE inf_le_left).op (s i) -
        M.presheaf.map (homOfLE inf_le_right).op (s k)) = 0
  simp only [map_sub,ModuleLocalGlue.res_comp]
  abel

/-- The kernel condition is exactly the native cocycle equation on each triple. -/
theorem differentialOne_eq_zero_iff (z : C1 p M U) :
    differentialOne p M U z = 0 ↔
      ∀ i j k,
        sres (modAb M) (triple_le₁₂ U i j k) (z (i,j)) +
          sres (modAb M) (triple_le₂₃ U i j k) (z (j,k)) =
        sres (modAb M) (triple_le₁₃ U i j k) (z (i,k)) := by
  constructor
  · intro hz i j k
    have h := congrFun hz (i,j,k)
    exact sub_eq_zero.mp h
  · intro hz
    funext ijk
    exact sub_eq_zero.mpr (hz ijk.1 ijk.2.1 ijk.2.2)

/-- Every actual degree-one cycle is a coboundary when the native cocycle
predicate holds for THIS cover. The produced preimage has the correct sign. -/
theorem differential_exact_of_cechH1Trivial
    (hCech : CechH1Trivial (modAb M) U) :
    Function.Exact (differential p M U) (differentialOne p M U) := by
  intro z
  constructor
  · intro hz
    have hc := (differentialOne_eq_zero_iff p M U z).mp hz
    obtain ⟨b,hb⟩ := hCech (fun i j => z (i,j)) hc
    refine ⟨fun i => -(b i),?_⟩
    funext ij
    change M.presheaf.map (homOfLE inf_le_left).op (-(b ij.1)) -
      M.presheaf.map (homOfLE inf_le_right).op (-(b ij.2)) = z ij
    rw [map_neg,map_neg]
    have h := hb ij.1 ij.2
    change z ij = M.presheaf.map (homOfLE inf_le_right).op (b ij.2) -
      M.presheaf.map (homOfLE inf_le_left).op (b ij.1) at h
    rw [h]
    abel
  · rintro ⟨s,rfl⟩
    exact differentialOne_differential p M U s

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.differentialOne
#print axioms VasiuICM.ActualCech.differentialOne_differential
#print axioms VasiuICM.ActualCech.differential_exact_of_cechH1Trivial
