import RequestProject.Vasiu.OriginalDivisorBasepointFreeCover
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The literal open complement of the original identity section. -/
def identityComplement : A.carrier.Opens := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  exact ⟨(Set.range A.one.base)ᶜ,A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩

@[simp] theorem mem_identityComplement (x : A.carrier) :
    x ∈ A.identityComplement ↔ x ∉ Set.range A.one.base := Iff.rfl

/-- The actual intersection with a principal identity chart is its actual
structure-sheaf basic open. The complement need not be affine. -/
theorem identityComplement_inter_eq_basicOpen
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    U.1 ⊓ A.identityComplement = A.carrier.basicOpen t := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hm (x : A.carrier) (hx : x ∈ U.1) :
      x ∈ Set.range A.one.base ↔ x ∉ A.carrier.basicOpen t := by
    have hh := Scheme.IdealSheafData.mem_support_iff_of_mem (I := A.one.ker) hx
    change x ∈ (A.one.ker.support : Set A.carrier) ↔
      x ∈ A.carrier.zeroLocus (A.one.ker.ideal U : Set Γ(A.carrier,U.1)) at hh
    rw [Scheme.Hom.support_ker,A.one.isClosedEmbedding.isClosed_range.closure_eq,
      hI,A.carrier.zeroLocus_span,A.carrier.zeroLocus_singleton] at hh
    exact hh
  ext x
  constructor
  · intro hx
    exact Classical.not_not.mp (fun hn => hx.2 ((hm x hx.1).mpr hn))
  · intro hx
    refine ⟨A.carrier.basicOpen_le t hx,?_⟩
    exact fun he => (hm x (A.carrier.basicOpen_le t hx)).mp he hx

theorem identityComplement_cover
    (U : A.carrier.Opens) (hpre : A.one ⁻¹ᵁ U = ⊤) :
    U ⊔ A.identityComplement = ⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x ∈ Set.range A.one.base
  · obtain ⟨s,rfl⟩ := hx
    left
    have hs : s ∈ A.one ⁻¹ᵁ U := by rw [hpre]; trivial
    exact hs
  · exact Or.inr hx

/-- Every ORIGINAL complement function has a bounded denominator on the
identity chart. This uses only affine localization on U, not affineness of C. -/
theorem identityComplement_exists_local_fraction
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (s : Γ(A.carrier,A.identityComplement)) :
    let hBC : A.carrier.basicOpen t ≤ A.identityComplement := by
      rw [← A.identityComplement_inter_eq_basicOpen U t hI]
      exact inf_le_right
    ∃ (n : ℕ) (a : Γ(A.carrier,U.1)),
      A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le t)).op a =
        (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le t)).op t)^n *
          A.carrier.presheaf.map (homOfLE hBC).op s := by
  dsimp only
  letI : Algebra Γ(A.carrier,U.1) Γ(A.carrier,A.carrier.basicOpen t) :=
    (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le t)).op).hom.toAlgebra
  letI : IsLocalization.Away t Γ(A.carrier,A.carrier.basicOpen t) :=
    U.2.isLocalization_basicOpen t
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t
    (A.carrier.presheaf.map (homOfLE (show A.carrier.basicOpen t ≤ A.identityComplement by
      rw [← A.identityComplement_inter_eq_basicOpen U t hI]
      exact inf_le_right)).op s)
  refine ⟨n,a,?_⟩
  exact ha.symm.trans (mul_comm _ _)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_inter_eq_basicOpen
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_exists_local_fraction
