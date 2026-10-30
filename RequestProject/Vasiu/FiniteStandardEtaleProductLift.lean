import RequestProject.Vasiu.FiniteStandardEtaleAffineCover
import RequestProject.Vasiu.StandardEtaleSquareZeroBaseChangeLift
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.RingHom.FinitePresentation

/-! The finite standard-étale cover is actually lifted, factor by factor, to a
finite product of standard-étale algebras with the literal tensor reduction. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C : Type u) [CommRing C] (I : Ideal C)
variable (A : Type u) [CommRing A] [Algebra (C ⧸ I) A]
variable [Algebra.Etale (C ⧸ I) A] [Module.FaithfullyFlat (C ⧸ I) A]

theorem exists_lifted_standardEtale_product :
    ∃ s : Finset A, ∃ Q : s → StandardEtalePair C,
      ∃ e : (C ⧸ I) ⊗[C] (∀ x : s, (Q x).Ring) ≃ₐ[C ⧸ I]
        (∀ x : s, Localization.Away (x : A)),
      Algebra.Etale C (∀ x : s, (Q x).Ring) ∧
        Module.FaithfullyFlat (C ⧸ I) (∀ x : s, Localization.Away (x : A)) := by
  classical
  obtain ⟨s,hs,hstd,hff⟩ := exists_finite_standardEtale_faithful_cover (C ⧸ I) A
  have h (x : s) : ∃ Q : StandardEtalePair C,
      Nonempty ((C ⧸ I) ⊗[C] Q.Ring ≃ₐ[C ⧸ I] Localization.Away (x : A)) := by
    letI := hstd x
    let P : StandardEtalePresentation (C ⧸ I) (Localization.Away (x : A)) :=
      Classical.choice inferInstance
    obtain ⟨Q,e,he⟩ := exists_standardEtale_tensor_quotient_lift C I P.P
    exact ⟨Q,⟨e.trans P.equivRing.symm⟩⟩
  choose Q hQ using h
  let e (x : s) : (C ⧸ I) ⊗[C] (Q x).Ring ≃ₐ[C ⧸ I] Localization.Away (x : A) :=
    Classical.choice (hQ x)
  refine ⟨s,Q,(Algebra.TensorProduct.piRight C (C ⧸ I) (C ⧸ I)
    (fun x : s => (Q x).Ring)).trans (AlgEquiv.piCongrRight e),?_,hff⟩
  exact { formallyEtale := inferInstance, finitePresentation := inferInstance }

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_lifted_standardEtale_product
