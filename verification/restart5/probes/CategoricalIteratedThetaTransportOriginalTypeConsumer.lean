import RequestProject.Reuse.CategoricalIteratedThetaTransport
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC uD vD uE vE
variable (C : Type uC) [Category.{vC} C]
  (D : Type uD) [Category.{vD} D]
  (E : Type uE) [Category.{vE} E]
  (F : C ⥤ C) (T : D ⥤ D) (H : C ⥤ (D ⥤ E))
  (θ : H ⋙ (Functor.whiskeringLeft D D E).obj T ≅ F ⋙ H)
def consume_dependentThetaIterateIso_transport (ηF : 𝟭 C ⟶ F) (ηT : 𝟭 D ⟶ T)
    (h : ∀ (X : C) (N : D), (H.map (ηF.app X)).app N =
      (H.obj X).map (ηT.app N) ≫ (θ.hom.app X).app N)
    (n : ℕ) (X : C) (N : D) :
  (H.map ((dependentNatTransIterate C F ηF n).app X)).app N =
    (H.obj X).map ((dependentNatTransIterate D T ηT n).app N) ≫
      (dependentThetaIterateIso C D E F T H θ n X).hom.app N :=
  dependentThetaIterateIso_transport.{uC,vC,uD,vD,uE,vE} C D E F T H θ ηF ηT h n X N
end VasiuICM
