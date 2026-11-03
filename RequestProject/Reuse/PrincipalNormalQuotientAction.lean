import RequestProject.Reuse.PrincipalNormalQuotient

noncomputable section
namespace VasiuICM
open scoped Pointwise
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A)

theorem principalNormalQuotient_torsion :
    Module.IsTorsionBy A ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) E := by
  apply (Module.isTorsionBy_quotient_iff _ E).mpr
  intro z
  rw [principalNormalMap_mem_range]
  exact ⟨z.2,rfl⟩

def principalNormalQuotientModule :
    Module (A ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) :=
  (principalNormalQuotient_torsion A L T E).module

theorem principalNormalQuotientModule_mk_smul (a : A)
    (z : (L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) :
    letI := principalNormalQuotientModule A L T E
    Ideal.Quotient.mk (Ideal.span {E}) a • z = a • z := rfl

def principalNormalQuotientResidueEquiv :
    letI := principalNormalQuotientModule A L T E
    ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) ≃ₗ[A ⧸ Ideal.span {E}]
      QuotSMulTop E T := by
  letI := principalNormalQuotientModule A L T E
  refine { (principalNormalQuotientEquiv A L T E).toAddEquiv with map_smul' := ?_ }
  intro a z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  change principalNormalQuotientEquiv A L T E (r • z) =
    r • principalNormalQuotientEquiv A L T E z
  exact (principalNormalQuotientEquiv A L T E).map_smul r z

theorem principalNormalQuotientResidueEquiv_mk (z : L × T) :
    principalNormalQuotientResidueEquiv A L T E (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk z.2 : QuotSMulTop E T) := rfl

end VasiuICM
