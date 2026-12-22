import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

/-! Full basis transport expressed by actual represented-section equations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated H.hom]
variable (E : Grp.mk G.overObj ≅ Grp.mk H.overObj)
variable (n : ℕ)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) G.hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (.of R))) H.hom)

theorem isDrinfeldBasisOver_of_groupIso_alignment
    (hA : schemeHomOverToOverHom A ≫ E.hom.hom.hom=schemeHomOverToOverHom A')
    (hB : schemeHomOverToOverHom B ≫ E.hom.hom.hom=schemeHomOverToOverHom B')
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) A B) : H.IsDrinfeldBasisOver n (𝟙 _) A' B' := by
  have hAA : G.groupObjectIsoSection H E (𝟙 _) A = A' := by
    apply Subtype.ext
    exact congrArg (fun z : Over.mk (𝟙 (Spec (.of R))) ⟶ H.overObj => z.left) hA
  have hBB : G.groupObjectIsoSection H E (𝟙 _) B = B' := by
    apply Subtype.ext
    exact congrArg (fun z : Over.mk (𝟙 (Spec (.of R))) ⟶ H.overObj => z.left) hB
  have ht := (G.isDrinfeldBasisOver_groupObjectIso_iff H E n (𝟙 _) A B).2 hb
  simpa only [hAA,hBB] using! ht

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.isDrinfeldBasisOver_of_groupIso_alignment
