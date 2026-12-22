import RequestProject.Vasiu.AffineQuotientMaximalStalk
import RequestProject.Vasiu.SelectedIdempotentSupport
import RequestProject.Vasiu.IdentityDivisorNumeratorGermSupport
import RequestProject.Vasiu.FieldSectionPointPrime

/-! Actual numerator support at precision b^n, not b^(n+1). Vanishing at all
other maximal localizations is derived from the original off-identity frame. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisorNumerator_localization_zero
    (s : Spec (.of K)) (W : A.carrier.affineOpens) (hx : A.one s ∈ W.1)
    (n : ℕ) (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    (p : MaximalSpectrum (Γ(A.carrier,W.1) ⧸ Ideal.span {b^n}))
    (hp : p.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {b^n})) ≠
      (W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal) :
    algebraMap (Γ(A.carrier,W.1) ⧸ Ideal.span {b^n}) (Localization.AtPrime p.asIdeal)
      (Ideal.Quotient.mk _ (A.identityDivisorNumerator n W b hb a)) = 0 := by
  obtain ⟨x,hxW,hpoint,E,hE⟩ := affineQuotientMaximal_exists_stalkEquiv W.1 W.2
    (Ideal.span {b^n}) p
  have hne : x ≠ A.one s := by
    intro h
    apply hp
    rw [← hpoint]
    subst x
    rfl
  have hoff : x ∉ Set.range A.one.base := by
    rintro ⟨s',hs'⟩
    apply hne
    simpa only [Subsingleton.elim s' s] using! hs'.symm
  apply E.injective
  rw [map_zero, hE]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hm := A.identityDivisorNumerator_germ_mem_span_off_identity n W b hb a x hxW hoff
  simpa only [Ideal.map_span, Set.image_singleton, map_pow] using! hm

theorem identityDivisorNumerator_selected_support
    (s : Spec (.of K)) (W : A.carrier.affineOpens) (hx : A.one s ∈ W.1)
    (n : ℕ) (hn : 0 < n) (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    (e : Γ(A.carrier,W.1) ⧸ Ideal.span {b^n}) (he : IsIdempotentElem e)
    (heq : Ideal.Quotient.mk
      ((W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal.map
        (Ideal.Quotient.mk (Ideal.span {b^n}))) e = 1) :
    Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n W b hb a) =
      e * Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n W b hb a) := by
  let J : Ideal Γ(A.carrier,W.1) := Ideal.span {b^n}
  let q := (W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hxclosed : IsClosed {A.one s} := by
    simpa only [Set.image_singleton] using! A.one.isClosedEmbedding.isClosedMap {s} isClosed_singleton
  letI : q.IsMaximal := W.2.primeIdealOf_isMaximal_of_isClosed ⟨A.one s,hx⟩ hxclosed
  let V : (Spec (.of K)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have hpre : A.one ⁻¹ᵁ W.1 = V.1 := by
    apply top_unique
    intro y hy
    change A.one y ∈ W.1
    simpa only [Subsingleton.elim y s] using! hx
  have hbq : b ∈ q := by
    change b ∈ (W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal
    rw [← IdentityChart.sectionIdeal_eq_primeIdealOf A.one W V hpre s (by trivial)]
    exact hb
  have hJq : J ≤ q := Ideal.span_le.mpr (by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    exact Ideal.pow_mem_of_mem q hbq n hn)
  letI : (q.map (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa only [Ideal.mk_ker] using! hJq)
  let q' : MaximalSpectrum (Γ(A.carrier,W.1) ⧸ J) :=
    ⟨q.map (Ideal.Quotient.mk J),inferInstance⟩
  apply selectedIdempotent_support _ q' e _ he heq
  intro p hp
  apply A.identityDivisorNumerator_localization_zero s W hx n b hb a p
  intro h
  change p.asIdeal.comap (Ideal.Quotient.mk J) = q at h
  apply hp
  apply MaximalSpectrum.ext
  change p.asIdeal = q.map (Ideal.Quotient.mk J)
  rw [← h]
  exact (Ideal.map_comap_of_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective p.asIdeal).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_localization_zero
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_selected_support
