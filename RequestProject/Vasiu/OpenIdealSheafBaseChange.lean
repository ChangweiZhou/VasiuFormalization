import RequestProject.Vasiu.OpenIdealSheafFiniteInf

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Genuine open base change for pushforward ideal sheaves, obtained by
pasting the actual closed-subscheme pullback with the supplied cartesian
square. There are no affine-preimage assumptions. -/
theorem idealSheaf_open_baseChange_map
    {X Y U V : Scheme.{u}} (p : U ⟶ X) (q : U ⟶ V)
    (i : X ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [QuasiCompact j]
    (H : IsPullback p q i j) (I : V.IdealSheafData) :
    (I.map j).comap i = (I.comap q).map p := by
  have H' : IsPullback (pullback.fst q I.subschemeι ≫ p)
      (pullback.snd q I.subschemeι) i (I.subschemeι ≫ j) :=
    (IsPullback.of_hasPullback q I.subschemeι).paste_horiz H
  have hk := idealSheaf_ker_comap_of_isPullback_open
    (I.subschemeι ≫ j) (pullback.fst q I.subschemeι ≫ p)
    (pullback.snd q I.subschemeι) i H'
  change (I.subschemeι ≫ j).ker.comap i = (pullback.fst q I.subschemeι).ker.map p
  rw [Scheme.IdealSheafData.map_ker]
  exact hk

/-- Finite compatible open-chart ideals have a genuine global extension:
the finite intersection of their actual pushforwards restricts EXACTLY to
every original chart ideal. Covering is only needed subsequently for uniqueness. -/
theorem idealSheaf_finite_open_glue_restrict
    {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (U : ι → Scheme.{u}) (i : ∀ a, U a ⟶ X)
    [∀ a, IsOpenImmersion (i a)] [∀ a, QuasiCompact (i a)]
    (I : ∀ a, (U a).IdealSheafData)
    (hcompat : ∀ a b,
      (I a).comap (pullback.fst (i a) (i b)) =
        (I b).comap (pullback.snd (i a) (i b))) (a : ι) :
    (⨅ b, (I b).map (i b)).comap (i a) = I a := by
  rw [idealSheaf_comap_iInf_of_isOpenImmersion]
  apply le_antisymm
  · exact (iInf_le _ a).trans (idealSheaf_comap_map_self_open (i a) (I a)).le
  · apply le_iInf
    intro b
    rw [idealSheaf_open_baseChange_map
      (pullback.fst (i a) (i b)) (pullback.snd (i a) (i b))
      (i a) (i b) (IsPullback.of_hasPullback (i a) (i b)) (I b),← hcompat a b]
    exact Scheme.IdealSheafData.le_map_comap (I a) (pullback.fst (i a) (i b))

end VasiuICM
#print axioms VasiuICM.idealSheaf_open_baseChange_map
#print axioms VasiuICM.idealSheaf_finite_open_glue_restrict
