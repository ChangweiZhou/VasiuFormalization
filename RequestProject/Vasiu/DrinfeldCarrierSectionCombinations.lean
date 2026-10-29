import RequestProject.Crystalline.IntrinsicDrinfeldBasis

/-! Exact represented-section combinations under an actual group-object
morphism. This is the algebraic leg of intrinsic Drinfeld ideal transport;
the basis predicate is not replaced by a torsion or point-count condition. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.DrinfeldCarrierTransport
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (.of R)))
  (F : G.overObj ⟶ H.overObj) [IsMonHom F]
  {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

def mapSection (P : SchemeHomOver t G.hom) : SchemeHomOver t H.hom :=
  overHomToSchemeHomOver (schemeHomOverToOverHom P ≫ F)

@[simp] theorem mapSection_val (P : SchemeHomOver t G.hom) :
    (mapSection G H F t P).1 = P.1 ≫ F.left := rfl

theorem mapSection_one :
    mapSection G H F t (G.toAnthropicRelativeGroupLaw.one t) =
      H.toAnthropicRelativeGroupLaw.one t := by
  apply Subtype.ext
  change ((1 : Over.mk t ⟶ G.overObj) ≫ F).left = (1 : Over.mk t ⟶ H.overObj).left
  exact congrArg (fun k : Over.mk t ⟶ H.overObj => k.left) (MonObj.one_comp F)

theorem mapSection_mul (P Q : SchemeHomOver t G.hom) :
    mapSection G H F t (G.toAnthropicRelativeGroupLaw.mul t P Q) =
      H.toAnthropicRelativeGroupLaw.mul t (mapSection G H F t P) (mapSection G H F t Q) := by
  apply Subtype.ext
  change (((schemeHomOverToOverHom P) * (schemeHomOverToOverHom Q)) ≫ F).left =
    (((schemeHomOverToOverHom P) ≫ F) * ((schemeHomOverToOverHom Q) ≫ F)).left
  exact congrArg (fun k : Over.mk t ⟶ H.overObj => k.left)
    (MonObj.mul_comp (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q) F)

theorem mapSection_nsmul (n : ℕ) (P : SchemeHomOver t G.hom) :
    mapSection G H F t (G.toAnthropicRelativeGroupLaw.nsmul t n P) =
      H.toAnthropicRelativeGroupLaw.nsmul t n (mapSection G H F t P) := by
  induction n with
  | zero => exact mapSection_one G H F t
  | succ n ih =>
    rw [GoodReductionJacobian.RelativeGroupLaw.nsmul_succ,
      GoodReductionJacobian.RelativeGroupLaw.nsmul_succ,mapSection_mul,ih]

theorem mapSection_linComb (P Q : SchemeHomOver t G.hom) (a b : ℕ) :
    mapSection G H F t (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      H.toAnthropicRelativeGroupLaw.linCombOver t
        (mapSection G H F t P) (mapSection G H F t Q) a b := by
  simp only [GoodReductionJacobian.RelativeGroupLaw.linCombOver,mapSection_mul,mapSection_nsmul]

theorem basisTupleOver_comp (n : ℕ) (P Q : SchemeHomOver t G.hom) (i : Fin (n*n)) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i ≫ F.left =
      H.toAnthropicRelativeGroupLaw.basisTupleOver n t
        (mapSection G H F t P) (mapSection G H F t Q) i := by
  exact congrArg Subtype.val (mapSection_linComb G H F t P Q (i.val / n) (i.val % n))

end VasiuICM.DrinfeldCarrierTransport
#print axioms VasiuICM.DrinfeldCarrierTransport.mapSection_one
#print axioms VasiuICM.DrinfeldCarrierTransport.mapSection_mul
#print axioms VasiuICM.DrinfeldCarrierTransport.mapSection_nsmul
#print axioms VasiuICM.DrinfeldCarrierTransport.mapSection_linComb
#print axioms VasiuICM.DrinfeldCarrierTransport.basisTupleOver_comp
