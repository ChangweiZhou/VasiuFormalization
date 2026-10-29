import RequestProject.Crystalline.TorsionScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (g : T ⟶ S)

theorem baseChange_one_isPullback :
    IsPullback (G.baseChange g).one g (pullback.fst G.hom g) G.one := by
  have h : IsPullback ((G.baseChange g).one ≫ pullback.snd G.hom g)
      g g (G.one ≫ G.hom) := by
    change IsPullback ((G.baseChange g).one ≫ (G.baseChange g).hom) g g _
    rw [(G.baseChange g).one_hom,G.one_hom]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact h.of_right (G.baseChange_one_comp_fst g)
    (IsPullback.of_hasPullback G.hom g).flip

theorem torsionBaseChange_isPullback (n : ℕ) :
    IsPullback ((G.baseChange g).torsionIncl n) (G.torsionBaseChange n g)
      (pullback.fst G.hom g) (G.torsionIncl n) := by
  have hk : IsPullback ((G.baseChange g).torsionStruct n)
      ((G.baseChange g).torsionIncl n) (G.baseChange g).one
      ((G.baseChange g).mulByN n) :=
    (IsPullback.of_hasPullback ((G.baseChange g).mulByN n) (G.baseChange g).one).flip
  have h := hk.paste_horiz (G.baseChange_one_isPullback g).flip
  rw [G.mulByN_baseChange g n] at h
  have h' : IsPullback (G.torsionBaseChange n g ≫ G.torsionStruct n)
      ((G.baseChange g).torsionIncl n) G.one
      (pullback.fst G.hom g ≫ G.mulByN n) := by
    rw [G.torsionBaseChange_comp_struct]
    exact h
  exact (h'.of_right (G.torsionBaseChange_comp_incl n g)
    (IsPullback.of_hasPullback (G.mulByN n) G.one).flip).flip

theorem torsionIncl_ker_comap_baseChange (n : ℕ) [IsSeparated G.hom] :
    (G.torsionIncl n).ker.comap (pullback.fst G.hom g) =
      ((G.baseChange g).torsionIncl n).ker := by
  let h := G.torsionBaseChange_isPullback g n
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChange_one_isPullback
#print axioms VasiuICM.CommGroupSchemeOver.torsionBaseChange_isPullback
#print axioms VasiuICM.CommGroupSchemeOver.torsionIncl_ker_comap_baseChange
