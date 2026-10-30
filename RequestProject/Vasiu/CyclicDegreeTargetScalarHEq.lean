import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

/-! Dependent target equality is used once, then scalar readbacks are on one
fixed native group. No isomorphism of independently chosen quotients is input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G H K : CommGroupSchemeOver (Spec (.of R)))
local notation "S" => Spec (CommRingCat.of R)
theorem cyclicImageFirst_heq_nsmul
    (hHK : H=K) (f : G.overObj ⟶ H.overObj) (g : G.overObj ⟶ K.overObj)
    [IsMonHom g] (hfg : HEq f g) (n : ℕ) (A : SchemeHomOver (𝟙 S) G.hom) :
    HEq (G.cyclicImageFirst H f (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n A))
      (K.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n (G.cyclicImageFirst K g A)) := by
  cases hHK
  have hf : f=g := eq_of_heq hfg
  subst f
  exact heq_of_eq (G.cyclicImageFirst_nsmul H g n A).symm

theorem cyclicDegreeImageSecond_heq_nsmul
    (hHK : H=K) (f : G.overObj ⟶ H.overObj) (g : G.overObj ⟶ K.overObj)
    [IsMonHom g] (hfg : HEq f g) (d n : ℕ) (B : SchemeHomOver (𝟙 S) G.hom) :
    HEq (G.cyclicDegreeImageSecond H d f (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n B))
      (K.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n (G.cyclicDegreeImageSecond K d g B)) := by
  cases hHK
  have hf : f=g := eq_of_heq hfg
  subst f
  exact heq_of_eq (G.cyclicDegreeImageSecond_nsmul H d g n B).symm
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicImageFirst_heq_nsmul
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeImageSecond_heq_nsmul
