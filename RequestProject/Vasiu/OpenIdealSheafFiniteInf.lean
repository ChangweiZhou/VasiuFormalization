import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Open restriction commutes with FINITE intersections of actual ideal
sheaves. The finite condition is explicit because native ideal_iInf needs it. -/
theorem idealSheaf_comap_iInf_of_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (I : ι → Y.IdealSheafData) :
    (⨅ i, I i).comap f = ⨅ i, (I i).comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_iInf,iInf_apply,Ideal.comap_iInf]

/-- A genuine open cartesian square identifies restriction of the kernel
ideal sheaf with the kernel of the actual base-changed map. -/
theorem idealSheaf_ker_comap_of_isPullback_open
    {X Y U V : Scheme.{u}} (f : X ⟶ Y) (f' : U ⟶ V)
    (iU : U ⟶ X) (iV : V ⟶ Y) [IsOpenImmersion iV] [QuasiCompact f]
    (H : IsPullback f' iU iV f) :
    f.ker.comap iV = f'.ker := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV H W).symm

/-- A quasi-compact open pushforward restricts to the ORIGINAL ideal sheaf.
This uses the actual self-base-change square, not an assumed extension. -/
theorem idealSheaf_comap_map_self_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) : (I.map f).comap f = I := by
  have H : IsPullback I.subschemeι (𝟙 I.subscheme) f (I.subschemeι ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h := idealSheaf_ker_comap_of_isPullback_open
    (I.subschemeι ≫ f) I.subschemeι (𝟙 I.subscheme) f H
  simpa only [Scheme.IdealSheafData.map,Scheme.IdealSheafData.ker_subschemeι] using! h

end VasiuICM
#print axioms VasiuICM.idealSheaf_comap_iInf_of_isOpenImmersion
#print axioms VasiuICM.idealSheaf_comap_map_self_open
