import RequestProject.Crystalline.GraphProductSupport

/-! # Recovering the exact graph-product ideal from a disjoint splitting

Disjoint closed graph images have comaximal ideals. Their product is therefore
their intersection. A coproduct isomorphism into an actual closed subscheme
identifies that intersection with the subscheme's kernel ideal.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Disjoint supports give the exact product/intersection identity, without reduction. -/
theorem idealSheaf_mul_eq_inf_of_disjoint_support {X : Scheme.{u}}
    (I J : X.IdealSheafData)
    (h : Disjoint (I.support : Set X) (J.support : Set X)) : I * J = I ⊓ J := by
  have hsup : I ⊔ J = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff _).mp (by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
      TopologicalSpace.Closeds.coe_bot]
    exact Set.disjoint_iff_inter_eq_empty.mp h)
  apply Scheme.IdealSheafData.ext
  funext U
  change I.ideal U * J.ideal U = I.ideal U ⊓ J.ideal U
  apply Ideal.mul_eq_inf_of_coprime
  exact congrArg (fun K : X.IdealSheafData => K.ideal U) hsup

variable {C S T : Scheme.{u}} (f : C ⟶ S) [IsSeparated f]
    {t : T ⟶ S} {r : ℕ}

/-- Pairwise disjoint graph sections have graph product equal to intersection. -/
theorem prodKerGraph_eq_iInf_of_pairwise_disjoint
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    (hdisj : Pairwise fun i j => Disjoint
      (Set.range (graphOver f (a i) (ha i)))
      (Set.range (graphOver f (a j) (ha j)))) :
    prodKerGraph f a ha = ⨅ i, (graphOver f (a i) (ha i)).ker := by
  revert a ha
  induction r with
  | zero =>
    intro a ha hdisj
    rw [prodKerGraph_zero]
    exact le_antisymm (le_iInf fun i => Fin.elim0 i) le_top
  | succ r ih =>
    intro a ha hdisj
    have htail : Pairwise fun i j : Fin r => Disjoint
        (Set.range (graphOver f (a i.succ) (ha i.succ)))
        (Set.range (graphOver f (a j.succ) (ha j.succ))) := by
      intro i j hij
      exact hdisj (fun h => hij (Fin.succ_inj.mp h))
    have hsupport : Disjoint
        ((graphOver f (a 0) (ha 0)).ker.support : Set ↥(pullback f t : Scheme.{u}))
        ((prodKerGraph f (fun i : Fin r => a i.succ)
          (fun i => ha i.succ)).support : Set ↥(pullback f t : Scheme.{u})) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hx' : x ∈ Set.range (graphOver f (a 0) (ha 0)) := by
        simpa only [Scheme.Hom.support_ker,
          (graphOver f (a 0) (ha 0)).isClosedEmbedding.isClosed_range.closure_eq] using hx
      obtain ⟨i, hi⟩ := (mem_support_prodKerGraph_iff f
        (fun i : Fin r => a i.succ) (fun i => ha i.succ) x).mp hy
      exact Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) hx' hi
    rw [prodKerGraph_succ, idealSheaf_mul_eq_inf_of_disjoint_support _ _ hsupport,
      ih (fun i => a i.succ) (fun i => ha i.succ) htail]
    apply le_antisymm
    · apply le_iInf
      intro i
      refine Fin.cases inf_le_left (fun j => ?_) i
      exact inf_le_right.trans (iInf_le _ j)
    · exact le_inf (iInf_le _ 0) (le_iInf fun i => iInf_le _ i.succ)

/-- A disjoint coproduct presentation determines the literal closed-subscheme ideal. -/
theorem prodKerGraph_eq_ker_of_isIso_sigmaDesc
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    {Z : Scheme.{u}} (j : Z ⟶ pullback f t) [IsClosedImmersion j]
    (b : Fin r → (T ⟶ Z)) [IsIso (Sigma.desc b)]
    (hfac : ∀ i, b i ≫ j = graphOver f (a i) (ha i))
    (hdisj : Pairwise fun i k => Disjoint
      (Set.range (graphOver f (a i) (ha i)))
      (Set.range (graphOver f (a k) (ha k)))) :
    prodKerGraph f a ha = j.ker := by
  rw [prodKerGraph_eq_iInf_of_pairwise_disjoint f a ha hdisj]
  have h := (Sigma.desc b ≫ j).iInf_ker_openCover_map_comp
    (sigmaOpenCover (fun _ : Fin r => T))
  change (⨅ i, (Sigma.ι (fun _ : Fin r => T) i ≫ (Sigma.desc b ≫ j)).ker) =
    (Sigma.desc b ≫ j).ker at h
  simpa only [Sigma.ι_desc_assoc, hfac, Scheme.Hom.ker_comp_of_isIso] using! h

end AlgebraicGeometry
