import RequestProject.Crystalline.GroupSchemeOver

/-! Small exact certificate; no actual localization expression is expanded
while its projections are generated. This stores the full operation data. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
structure GroupOverlapCertificate {S T : Scheme.{u}}
    (G H : CommGroupSchemeOver T) (qG : S ⟶ G.carrier) (qH : S ⟶ H.carrier) where
  iso : G.carrier ≅ H.carrier
  hom_readback : qG ≫ iso.hom = qH
  inv_readback : qH ≫ iso.inv = qG
  over : iso.hom ≫ H.hom = G.hom
  one : G.one ≫ iso.hom = H.one
  inv : G.inv ≫ iso.hom = iso.hom ≫ H.inv
  mul : G.mul ≫ iso.hom = pullback.map G.hom G.hom H.hom H.hom
    iso.hom iso.hom (𝟙 T) (by simpa using! over.symm) (by simpa using! over.symm) ≫ H.mul
end VasiuICM
#check VasiuICM.GroupOverlapCertificate
