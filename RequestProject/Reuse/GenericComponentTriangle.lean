import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/- Generic categorical certificate: component triangles from literal projections. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
  {P C K N B Q F T : 𝒞}
  (pa : P ⟶ C) (va : K ⟶ C)
  (E : N ≅ pullback pa va) (e : pullback pa va ≅ B) (D : Q ≅ B)
  (nP : N ⟶ P) (nF : N ⟶ F) (b : B ⟶ K) (k : K ⟶ F) [Mono k]
  (u : T ⟶ N) (v : T ⟶ Q) (r : T ⟶ B)
  (hEP : E.hom ≫ pullback.fst pa va = nP)
  (hEF : E.hom ≫ pullback.snd pa va ≫ k = nF)
  (heb : e.inv ≫ pullback.snd pa va = b)
  (huP : u ≫ nP = r ≫ e.inv ≫ pullback.fst pa va)
  (huF : u ≫ nF = r ≫ b ≫ k)
  (hv : v ≫ D.hom = r)

include hEP hEF heb huP huF hv in
/-- Projection certificates determine the exact component comparison triangle. -/
theorem component_triangle_of_projections :
    u ≫ (E ≪≫ e ≪≫ D.symm).hom = v := by
  have hbek : e.inv ≫ pullback.snd pa va ≫ k = b ≫ k := by
    simpa only [Category.assoc] using! congrArg (fun f => f ≫ k) heb
  have hL : u ≫ E.hom = r ≫ e.inv := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hEP] using! huP
    · apply (cancel_mono k).1
      simpa only [Category.assoc, hEF, hbek] using! huF
  have hB : u ≫ E.hom ≫ e.hom = r := by
    have h := congrArg (fun f => f ≫ e.hom) hL
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using! h
  apply (cancel_mono D.hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hB] using hv.symm

end VasiuICM
#print axioms VasiuICM.component_triangle_of_projections
