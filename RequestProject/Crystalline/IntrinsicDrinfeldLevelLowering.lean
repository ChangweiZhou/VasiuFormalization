import RequestProject.Crystalline.IntrinsicDrinfeldKernelComponents
import RequestProject.Crystalline.EtaleGraphCoverIdeal

/-! # Genuine level forgetting for intrinsic Drinfeld bases

The scaled generators give the actual lower kernel's disjoint graph cover.
The proof identifies its components through the upper basis and the modular
annihilator equivalence, then recovers equality of the exact ideal sheaves.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

/-- An actual torsion section lifts into the literal base-changed kernel ideal. -/
def torsionSectionToIdeal (m : ℕ) (P : SchemeHomOver t G.hom)
    (hP : P.1 ≫ G.mulByN m = t ≫ G.one) : T ⟶ (G.torsionIdealOver m t).subscheme :=
  (G.isPullback_torsionIdealToTorsion m t).lift
    (pullback.lift P.1 t hP) (𝟙 T) (by
      change pullback.lift P.1 t hP ≫ pullback.snd (G.mulByN m) G.one = 𝟙 T ≫ t
      rw [pullback.lift_snd, Category.id_comp])

@[reassoc] theorem torsionSectionToIdeal_over (m : ℕ) (P : SchemeHomOver t G.hom)
    (hP : P.1 ≫ G.mulByN m = t ≫ G.one) :
    G.torsionSectionToIdeal t m P hP ≫
      ((G.torsionIdealOver m t).subschemeι ≫ pullback.snd G.hom t) = 𝟙 T :=
  (G.isPullback_torsionIdealToTorsion m t).lift_snd _ _ _

@[reassoc] theorem torsionSectionToIdeal_subschemeι (m : ℕ)
    (P : SchemeHomOver t G.hom) (hP : P.1 ≫ G.mulByN m = t ≫ G.one) :
    G.torsionSectionToIdeal t m P hP ≫ (G.torsionIdealOver m t).subschemeι =
      graphOver G.hom P.1 P.2 := by
  have hf : G.torsionSectionToIdeal t m P hP ≫ G.torsionIdealToTorsion m t =
      pullback.lift P.1 t hP :=
    (G.isPullback_torsionIdealToTorsion m t).lift_fst _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, graphOver_fst, ← G.torsionIdealToTorsion_incl,
      ← Category.assoc, hf]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, G.torsionSectionToIdeal_over, graphOver_snd]

/-- Divisibility of positive levels preserves the genuine divisor basis condition. -/
theorem IsDrinfeldBasisOver.lower_schemeTest [SmoothOfRelativeDimension 1 G.hom]
    {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) :
    G.IsDrinfeldBasisOver m t
      (G.toAnthropicRelativeGroupLaw.nsmul t (n / m) P)
      (G.toAnthropicRelativeGroupLaw.nsmul t (n / m) Q) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨hP, hQ⟩ := h.generators_pow_eq_one G t hn
  let Pm := G.toAnthropicRelativeGroupLaw.nsmul t (n / m) P
  let Qm := G.toAnthropicRelativeGroupLaw.nsmul t (n / m) Q
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver m t Pm Qm
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over m t Pm Qm
  let A := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let hA := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  let σ : Fin (m * m) → Fin (n * n) := fun i =>
    DrinfeldIndex.pairEquiv
      (DrinfeldIndex.lower (n := n) (DrinfeldIndex.pairEquiv.symm i).1,
        DrinfeldIndex.lower (n := n) (DrinfeldIndex.pairEquiv.symm i).2)
  have hσ : Function.Injective σ := by
    intro i j hij
    have he := DrinfeldIndex.pairEquiv.injective hij
    apply DrinfeldIndex.pairEquiv.symm.injective
    exact Prod.ext
      (DrinfeldIndex.lower_injective hmn (congrArg Prod.fst he))
      (DrinfeldIndex.lower_injective hmn (congrArg Prod.snd he))
  have hcoords (z : ZMod m × ZMod m) :
      a (DrinfeldIndex.pairEquiv z) = A (DrinfeldIndex.pairEquiv
        (DrinfeldIndex.lower (n := n) z.1, DrinfeldIndex.lower (n := n) z.2)) := by
    calc
      a (DrinfeldIndex.pairEquiv z) =
          (G.toAnthropicRelativeGroupLaw.linCombOver t Pm Qm z.1.val z.2.val).1 := by
        simp only [a, RelativeGroupLaw.basisTupleOver,
          DrinfeldIndex.pairEquiv_val_div, DrinfeldIndex.pairEquiv_val_mod]
      _ = (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd
          (DrinfeldIndex.lower (n := n) z.1, DrinfeldIndex.lower (n := n) z.2))).left :=
        (G.drinfeldIndexHom_lower_left t hmn P Q hP hQ z).symm
      _ = _ := G.drinfeldIndexHom_left t P Q hP hQ _
  have hsections (i : Fin (m * m)) : a i = A (σ i) := by
    simpa only [Equiv.apply_symm_apply] using! hcoords (DrinfeldIndex.pairEquiv.symm i)
  have hgraphs (i : Fin (m * m)) :
      graphOver G.hom (a i) (ha i) = graphOver G.hom (A (σ i)) (hA (σ i)) := by
    apply pullback.hom_ext
    · simpa only [graphOver_fst] using! hsections i
    · simp only [graphOver_snd]
  have hdisj : Pairwise fun i j => Disjoint
      (Set.range (graphOver G.hom (a i) (ha i)))
      (Set.range (graphOver G.hom (a j) (ha j))) := by
    intro i j hij
    rw [hgraphs, hgraphs]
    exact h.graph_ranges_disjoint G t (fun he => hij (hσ he))
  have hPm : (schemeHomOverToOverHom Pm) ^ m = 1 := by
    dsimp only [Pm]
    rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hmn]
    exact hP
  have hQm : (schemeHomOverToOverHom Qm) ^ m = 1 := by
    dsimp only [Qm]
    rw [G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.div_mul_cancel hmn]
    exact hQ
  have hkilled (i : Fin (m * m)) : a i ≫ G.mulByN m = t ≫ G.one := by
    apply (G.section_pow_eq_one_iff t
      (G.toAnthropicRelativeGroupLaw.linCombOver t Pm Qm (i.val / m) (i.val % m)) m).mp
    rw [G.toAnthropicRelativeGroupLaw_linComb, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm (i.val / m) m, Nat.mul_comm (i.val % m) m,
      pow_mul, pow_mul, hPm, hQm, one_pow, one_pow, one_mul]
  let b (i : Fin (m * m)) : T ⟶ (G.torsionIdealOver m t).subscheme :=
    G.torsionSectionToIdeal t m ⟨a i, ha i⟩ (hkilled i)
  have hb (i : Fin (m * m)) : b i ≫ (G.torsionIdealOver m t).subschemeι =
      graphOver G.hom (a i) (ha i) :=
    G.torsionSectionToIdeal_subschemeι t m ⟨a i, ha i⟩ (hkilled i)
  have hcover (x : (G.torsionIdealOver m t).subscheme) :
      ∃ i y, graphOver G.hom (a i) (ha i) y = (G.torsionIdealOver m t).subschemeι x := by
    obtain ⟨v, y, hv, hxy⟩ := h.exists_annihilated_index G t hn hmn x
    have hv1 : (m : ZMod n) * v.1 = 0 := by
      have hh := congrArg Prod.fst hv
      change m • v.1 = 0 at hh
      simpa only [nsmul_eq_mul] using! hh
    have hv2 : (m : ZMod n) * v.2 = 0 := by
      have hh := congrArg Prod.snd hv
      change m • v.2 = 0 at hh
      simpa only [nsmul_eq_mul] using! hh
    obtain ⟨z1, hz1, _⟩ := (DrinfeldIndex.mul_eq_zero_iff_exists_lower hmn v.1).mp hv1
    obtain ⟨z2, hz2, _⟩ := (DrinfeldIndex.mul_eq_zero_iff_exists_lower hmn v.2).mp hv2
    have hσz : σ (DrinfeldIndex.pairEquiv (z1, z2)) = DrinfeldIndex.pairEquiv v := by
      simp only [σ, Equiv.symm_apply_apply]
      exact congrArg DrinfeldIndex.pairEquiv (Prod.ext hz1 hz2)
    refine ⟨DrinfeldIndex.pairEquiv (z1, z2), y, ?_⟩
    rw [hgraphs, hσz]
    exact hxy
  haveI : Etale ((G.torsionIdealOver m t).subschemeι ≫ pullback.snd G.hom t) :=
    G.torsionIdealStruct_property (@Etale) m t inferInstance
  apply (G.isDrinfeldBasisOver_iff m t Pm Qm).mpr
  exact prodKerGraph_eq_of_etale_graph_cover G.hom a ha
    (G.torsionIdealOver m t) b hb hdisj hcover

end VasiuICM.CommGroupSchemeOver

#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.lower_schemeTest
