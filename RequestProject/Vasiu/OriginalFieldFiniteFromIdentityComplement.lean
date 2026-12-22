import RequestProject.Vasiu.AbelianCurveIntegral
import RequestProject.Vasiu.AbelianIdentityCartierChart
import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.ProperCurveFiniteMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! 
Finite original field map from exact inverse image of the identity complement.
No nonconstancy, perfect-field, target-integrality, or source-affineness premise.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM.RationalExtension

theorem generic_image_not_closed_of_separating_set
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [IrreducibleSpace X]
    (f : X → Y) (hf : Continuous f) (W : Set Y)
    (a b : X) (ha : f a ∈ W) (hb : f b ∉ W) :
    ¬ IsClosed ({f (genericPoint X)} : Set Y) := by
  intro hc
  have he (x : X) : f x = f (genericPoint X) :=
    Set.mem_singleton_iff.mp
      (((genericPoint_specializes x).map hf).mem_closed hc (Set.mem_singleton _))
  apply hb
  have hab : f a = f b := (he a).trans (he b).symm
  exact hab ▸ ha

end VasiuICM.RationalExtension

namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual original Cartier chart supplies a point off the identity;
there is no supplied nonconstancy or complement-nonemptiness hypothesis. -/
theorem identityComplement_nonempty_of_field :
    (A.identityComplement : Set A.carrier).Nonempty := by
  letI : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨V,U,hsV,hUV,hpre,t,ht,hI⟩ := A.exists_identity_cartier_affineChart s
  have hsU : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hsV
  letI : Nonempty U.1 := ⟨⟨A.one s, hsU⟩⟩
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  by_contra hn
  have hC : A.identityComplement = ⊥ := by
    ext x
    constructor
    · intro hx
      exact False.elim (hn ⟨x,hx⟩)
    · intro hx
      exact False.elim hx
  have hb : A.carrier.basicOpen t = ⊥ := by
    rw [← A.identityComplement_inter_eq_basicOpen U t hI, hC]
    simp
  exact ht0 ((AlgebraicGeometry.basicOpen_eq_bot_iff t).mp hb)

theorem identityComplement_ne_top_of_field : A.identityComplement ≠ ⊤ := by
  intro hC
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  have hx : A.one s ∈ A.identityComplement := by rw [hC]; trivial
  exact (A.mem_identityComplement (A.one s)).mp hx ⟨s,rfl⟩

/-- Applies to the SAME actual morphism, with the exact inverse-image equality
proved from its chart readbacks. The target need not be integral or smooth. -/
theorem isFinite_of_identityComplement_preimage_of_field
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of K)) [IsSeparated sY]
    (g : A.carrier ⟶ Y) (hover : g ≫ sY = A.hom)
    (W : Y.Opens) (hW : g ⁻¹ᵁ W = A.identityComplement) : IsFinite g := by
  letI : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  apply RationalExtension.isFinite_of_proper_smoothCurve_over_base
    K A.hom sY g hover
  obtain ⟨a,ha⟩ := A.identityComplement_nonempty_of_field
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  apply RationalExtension.generic_image_not_closed_of_separating_set
    g g.continuous (W : Set Y) a (A.one s)
  · change a ∈ g ⁻¹ᵁ W
    rwa [hW]
  · intro hb
    have hc : A.one s ∈ A.identityComplement := by
      rw [← hW]
      exact hb
    exact (A.mem_identityComplement (A.one s)).mp hc ⟨s,rfl⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_nonempty_of_field
#print axioms VasiuICM.AbelianSchemeCore.isFinite_of_identityComplement_preimage_of_field
