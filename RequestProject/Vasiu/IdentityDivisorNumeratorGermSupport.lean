import RequestProject.Vasiu.IdentityDivisorNumeratorOffIdentity

/-! The actual numerator is locally divisible by the SAME denominator power
at every point outside the original identity image. No point-closedness,
global ideal generator, or chosen dual frame is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityDivisorNumerator_germ_mem_span_off_identity
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    (y : A.carrier) (hy : y ∈ W.1)
    (hyoff : y ∉ Set.range A.one.base) :
    A.carrier.presheaf.germ W.1 y hy (A.identityDivisorNumerator n W b hb a) ∈
      Ideal.span {(A.carrier.presheaf.germ W.1 y hy b) ^ n} := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let O : A.carrier.Opens :=
    ⟨(Set.range A.one.base)ᶜ, A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V : A.carrier.Opens := W.1 ⊓ O
  have hyV : y ∈ V := ⟨hy, hyoff⟩
  have hVW : V ≤ W.1 := inf_le_left
  have hV : ∀ p ∈ V, p ∉ Set.range A.one.base := fun _ hp => hp.2
  obtain ⟨f, hf⟩ := A.identityDivisorNumerator_off_identity n W b hb a hVW hV
  have hg := congrArg (fun z : Γ(A.carrier,V) =>
    A.carrier.presheaf.germ V y hyV z) hf
  dsimp only at hg
  rw [map_mul, map_pow] at hg
  rw [A.carrier.presheaf.germ_res_apply (homOfLE hVW) y hyV,
    A.carrier.presheaf.germ_res_apply (homOfLE hVW) y hyV] at hg
  rw [hg]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_germ_mem_span_off_identity
