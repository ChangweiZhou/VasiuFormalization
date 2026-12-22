import RequestProject.Vasiu.OriginalPrincipalRestrictionAwayBijective
import RequestProject.Vasiu.CanonicalAwayBijectiveConjugation
import RequestProject.Vasiu.FiniteCanonicalAwayCoverDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact original common-principal certificates transported to the SAME
ambient model map, with denominators defined from its given comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

 theorem principalOverlap_model_certificates
    (U V : A.carrier.affineOpens) (hUV : IsAffineOpen (U.1 ⊓ V.1))
    (D : AffinePrincipalOverlapData U V)
    {B C : Type u} [CommRing B] [CommRing C]
    (ψ : B →+* C) (eB : B ≃+* Γ(A.carrier,U.1))
    (eC : C ≃+* Γ(A.carrier,U.1 ⊓ V.1))
    (hψ : ∀ z, eC (ψ z) =
      (A.carrier.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op)
        (eB z)) :
    Ideal.span (Set.range (fun i : D.points => ψ (eB.symm (D.left i)))) = ⊤ ∧
    ∀ i : D.points, Function.Bijective
      (Localization.awayMap ψ (eB.symm (D.left i))) := by
  classical
  have hi (i : D.points) : ψ (eB.symm (D.left i)) = eC.symm (D.overlapCoefficient i) := by
    apply eC.injective
    rw [eC.apply_symm_apply,hψ,eB.apply_symm_apply]
    rfl
  constructor
  · have hc := finite_unitIdeal_map D.overlapCoefficient eC.symm.toRingHom
      (D.overlapCoefficient_span_eq_top hUV)
    simpa only [hi] using! hc
  · intro i
    apply canonicalAway_bijective_of_equiv_square ψ
      (A.carrier.presheaf.map (homOfLE (show U.1 ⊓ V.1 ≤ U.1 from inf_le_left)).op).hom
      eB eC hψ (eB.symm (D.left i))
    rw [eB.apply_symm_apply]
    exact A.principalOverlap_restriction_awayMap_bijective U V hUV D i

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.principalOverlap_model_certificates
