import RequestProject.Reuse.CategoricalIteratedThetaIso
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC uD vD uE vE
variable (C : Type uC) [Category.{vC} C]
  (D : Type uD) [Category.{vD} D]
  (E : Type uE) [Category.{vE} E]
  (F : C ⥤ C) (T : D ⥤ D) (H : C ⥤ (D ⥤ E))
  (θ : H ⋙ (Functor.whiskeringLeft D D E).obj T ≅ F ⋙ H)
theorem dependentThetaIterateIso_transport (ηF : 𝟭 C ⟶ F) (ηT : 𝟭 D ⟶ T)
    (h : ∀ (X : C) (N : D), (H.map (ηF.app X)).app N =
      (H.obj X).map (ηT.app N) ≫ (θ.hom.app X).app N)
    (n : ℕ) (X : C) (N : D) :
  (H.map ((dependentNatTransIterate C F ηF n).app X)).app N =
    (H.obj X).map ((dependentNatTransIterate D T ηT n).app N) ≫
      (dependentThetaIterateIso C D E F T H θ n X).hom.app N := by
  induction n with
  | zero =>
    change (H.map (𝟙 X)).app N =
      (H.obj X).map (𝟙 N) ≫ 𝟙 ((H.obj X).obj N)
    rw [H.map_id, (H.obj X).map_id]
    exact (Category.id_comp _).symm
  | succ n ih =>
    have hleft := congrArg ((H.obj X).map)
      (dependentNatTransIterate_leftSucc_app D T ηT n N)
    simp only [Functor.map_comp] at hleft
    have hnat := (dependentThetaIterateIso C D E F T H θ n X).hom.naturality
      (ηT.app N)
    simp only [Functor.comp_map] at hnat
    rw [dependentNatTransIterate_succ_app, H.map_comp, NatTrans.comp_app,
      ih, h ((dependentEndofunctorIterate C F n).obj X) N]
    simp only [dependentThetaIterateIso_succ, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp]
    have hn := congrArg (fun q =>
      (H.obj X).map ((dependentNatTransIterate D T ηT n).app N) ≫ q ≫
        (θ.hom.app ((dependentEndofunctorIterate C F n).obj X)).app N) hnat.symm
    have hl := congrArg (fun q => q ≫
      (dependentThetaIterateIso C D E F T H θ n X).hom.app (T.obj N) ≫
        (θ.hom.app ((dependentEndofunctorIterate C F n).obj X)).app N) hleft.symm
    simp only [Category.assoc] at hn hl ⊢
    exact hn.trans hl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentThetaIterateIso_transport
#print axioms VasiuICM.dependentThetaIterateIso_transport
