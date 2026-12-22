import RequestProject.Vasiu.OriginalAffineStalkDifferential

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME original global differential has the SAME stalk differential
computed from any two affine neighborhoods. Their intersection need not be affine. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

 theorem originalGlobalStalkDifferential_restrict
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler,⊤)) (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (x : X) (hx : x ∈ V) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    originalGlobalStalkDifferential f ω V hV x hx =
      originalGlobalStalkDifferential f ω U hU x (h hx) := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  have hr : f.kaehler.presheaf.map (homOfLE h).op
      (f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω) =
      f.kaehler.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ω := by
    have he : (homOfLE (show U ≤ ⊤ from le_top)).op ≫ (homOfLE h).op =
        (homOfLE (show V ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom
      (f.kaehler.presheaf.map_comp (homOfLE (show U ≤ ⊤ from le_top)).op
        (homOfLE h).op) ω).symm.trans
      (congrArg (fun k => f.kaehler.presheaf.map k ω) he)
  have hm := originalAffineStalkDifferential_restrict f U V hU hV h x hx
    (f.kaehler.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω)
  rw [hr] at hm
  exact hm

 theorem originalGlobalStalkDifferential_independent
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler,⊤)) (U W : X.Opens)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (x : X) (hxU : x ∈ U) (hxW : x ∈ W) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    originalGlobalStalkDifferential f ω U hU x hxU =
      originalGlobalStalkDifferential f ω W hW x hxW := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  obtain ⟨_,⟨O,hO,rfl⟩,hxO,hOUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ U ⊓ W from ⟨hxU,hxW⟩) (U ⊓ W).2
  have hOU : O ≤ U := hOUW.trans inf_le_left
  have hOW : O ≤ W := hOUW.trans inf_le_right
  exact (originalGlobalStalkDifferential_restrict f ω U O hU hO hOU x hxO).symm.trans
    (originalGlobalStalkDifferential_restrict f ω W O hW hO hOW x hxO)

end VasiuICM
#print axioms VasiuICM.originalGlobalStalkDifferential_independent
