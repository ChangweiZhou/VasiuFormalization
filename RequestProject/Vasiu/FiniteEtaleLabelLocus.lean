import RequestProject.Vasiu.FiniteEtaleSectionClopen

/-! The actual clopen locus where a finite list of sections labels every
point of a finite étale fibre exactly once. Both missing points and collisions
are excluded by explicit clopen sets. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteEtaleSectionLocus
variable {X S : Scheme.{u}} (p : X ⟶ S) [IsFinite p] [Etale p]
  {ι : Type v} [Finite ι] (a : ι → (S ⟶ X)) (ha : ∀i,a i ≫ p=𝟙 S)

def labelCollisionSet : Set S :=
  ⋃ z : {ij : ι×ι // ij.1≠ij.2}, {x : S | a z.val.1 x=a z.val.2 x}

include p ha in
theorem labelCollisionSet_isClopen : IsClopen (labelCollisionSet a) :=
  isClopen_iUnion_of_finite (fun z => section_collision_isClopen p _ _ (ha _) (ha _))

def labelMissingImage : Set S := p '' (⋃i,Set.range (a i))ᶜ

include ha in
theorem labelMissingImage_isClopen : IsClopen (labelMissingImage p a) :=
  image_isClopen p (isClopen_iUnion_of_finite
    (fun i => section_range_isClopen p (a i) (ha i))).compl

def labelLocus : S.Opens :=
  ⟨(labelMissingImage p a ∪ labelCollisionSet a)ᶜ,
    ((labelMissingImage_isClopen p a ha).union
      (labelCollisionSet_isClopen p a ha)).compl.isOpen⟩

theorem labelLocus_isClopen : IsClopen (labelLocus p a ha : Set S) :=
  ((labelMissingImage_isClopen p a ha).union
    (labelCollisionSet_isClopen p a ha)).compl

theorem mem_labelLocus_iff (x : S) : x∈labelLocus p a ha ↔
    Function.Injective (fun i => a i x) ∧
    ∀y : X,p y=x → ∃i,a i x=y := by
  change x∉labelMissingImage p a ∪ labelCollisionSet a ↔ _
  constructor
  · intro hx
    have hmiss : x∉labelMissingImage p a := fun h => hx (Or.inl h)
    have hcoll : x∉labelCollisionSet a := fun h => hx (Or.inr h)
    constructor
    · intro i j hij
      by_contra hne
      exact hcoll (Set.mem_iUnion.mpr ⟨⟨(i,j),hne⟩,hij⟩)
    · intro y hy
      have hyin : y∈⋃i,Set.range (a i) := by
        by_contra hn
        exact hmiss ⟨y,hn,hy⟩
      obtain ⟨i,z,hz⟩ := Set.mem_iUnion.mp hyin
      have hzx : z=x := by
        have hh := congrArg p hz
        change (a i ≫ p) z=p y at hh
        rw [ha i] at hh
        change z=p y at hh
        exact hh.trans hy
      subst z
      exact ⟨i,hz⟩
  · rintro ⟨hinj,hcov⟩ (hmiss|hcoll)
    · obtain ⟨y,hy,hpy⟩ := hmiss
      obtain ⟨i,hi⟩ := hcov y hpy
      exact hy (Set.mem_iUnion.mpr ⟨i,x,hi⟩)
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hcoll
      exact z.property (hinj hz)

end VasiuICM.FiniteEtaleSectionLocus
#print axioms VasiuICM.FiniteEtaleSectionLocus.labelLocus_isClopen
#print axioms VasiuICM.FiniteEtaleSectionLocus.mem_labelLocus_iff
