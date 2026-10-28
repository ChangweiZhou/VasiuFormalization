import RequestProject.Vasiu.ProperSurjectiveLocalClopenDescent

/-! Actual finite jointly-surjective proper covers suffice for local clopen
descent; no disjoint-union scheme or preexisting global clopen lift is assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem finiteProper_local_closedFibre_clopen_descends
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProper p]
    {ι : Type v} [Finite ι] (Y : ι → Scheme.{u}) (π : ∀ i, Y i ⟶ X)
    [∀ i, IsProper (π i)]
    (hcover : ∀ x : X, ∃ i, ∃ y : Y i, π i y = x)
    (W : Set X) (U : ∀ i, Set (Y i)) (hU : ∀ i, IsClopen (U i))
    (htrace : ∀ i (y : Y i), p (π i y) = IsLocalRing.closedPoint R →
      (y ∈ U i ↔ π i y ∈ W)) :
    ∃ V : Set X, IsClopen V ∧ ∀ x : X,
      p x = IsLocalRing.closedPoint R → (x ∈ V ↔ x ∈ W) := by
  let A : Set X := ⋃ i, π i '' U i
  let B : Set X := ⋃ i, π i '' (U i)ᶜ
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun i => (π i).isClosedMap _ (hU i).1)
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i => (π i).isClosedMap _ (hU i).2.isClosed_compl)
  have hdisj : A ∩ B = ∅ := by
    apply proper_local_closed_empty_of_closedFibre_empty p _ (hA.inter hB)
    intro x hx hx0
    obtain ⟨i,y,hy,hyx⟩ := Set.mem_iUnion.mp hx.1
    obtain ⟨j,z,hz,hzx⟩ := Set.mem_iUnion.mp hx.2
    have hw : x ∈ W := by
      rw [← hyx]
      exact (htrace i y (hyx ▸ hx0)).mp hy
    apply hz
    exact (htrace j z (hzx ▸ hx0)).mpr (hzx ▸ hw)
  have hcomp : Aᶜ = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,y,rfl⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨i,y,(fun hy => hx (Set.mem_iUnion.mpr ⟨i,y,hy,rfl⟩)),rfl⟩
    · intro hxB hxA
      have hx : x ∈ A ∩ B := ⟨hxA,hxB⟩
      rw [hdisj] at hx
      exact hx
  refine ⟨A,⟨hA,?_⟩,?_⟩
  · rw [← isClosed_compl_iff,hcomp]
    exact hB
  intro x hx0
  constructor
  · intro hx
    obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    exact (htrace i y hx0).mp hy
  · intro hx
    obtain ⟨i,y,rfl⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i,y,(htrace i y hx0).mpr hx,rfl⟩
end VasiuICM
#print axioms VasiuICM.finiteProper_local_closedFibre_clopen_descends
