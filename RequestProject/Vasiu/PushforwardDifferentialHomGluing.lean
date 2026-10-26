import RequestProject.Vasiu.AffineOverlapModuleHomGluingTop
import RequestProject.Vasiu.AffineChartPushforwardDifferentialCounit

/-! Geometric affine-overlap gluing, before any function-field trace context.
The actual pushforward differential source counit is produced internally. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ Y) [IsAffineHom g]
    (N : Y.Modules) {U V : Y.Opens} (hUV : IsAffineOpen (U ⊓ V))
    (φ : ((pushforward g).obj sX.kaehler).restrict U.ι ⟶ N.restrict U.ι)
    (ψ : ((pushforward g).obj sX.kaehler).restrict V.ι ⟶ N.restrict V.ι)
    (hcompat : ∀ s : Γ((pushforward g).obj sX.kaehler,U ⊓ V),
      openModuleHomApp ((pushforward g).obj sX.kaehler) N U (U ⊓ V) φ inf_le_left s =
      openModuleHomApp ((pushforward g).obj sX.kaehler) N V (U ⊓ V) ψ inf_le_right s)
    (hcover : U ⊔ V = ⊤)

def gluePushforwardDifferentialHoms : (pushforward g).obj sX.kaehler ⟶ N := by
  letI := affineChart_pushforward_originalDifferential_isIso_fromTildeΓ sX g (U ⊓ V) hUV
  exact glueModuleHomsOfAffineOverlap ((pushforward g).obj sX.kaehler) N
    hUV φ ψ hcompat hcover

theorem gluePushforwardDifferentialHoms_top_left
    (s : Γ((pushforward g).obj sX.kaehler,U)) :
    Scheme.Modules.Hom.app (gluePushforwardDifferentialHoms sX g N hUV φ ψ hcompat hcover) U s =
      openModuleHomApp ((pushforward g).obj sX.kaehler) N U U φ le_rfl s := by
  letI := affineChart_pushforward_originalDifferential_isIso_fromTildeΓ sX g (U ⊓ V) hUV
  exact glueModuleHomsOfAffineOverlap_top_left ((pushforward g).obj sX.kaehler) N
    hUV φ ψ hcompat hcover s

theorem gluePushforwardDifferentialHoms_top_right
    (s : Γ((pushforward g).obj sX.kaehler,V)) :
    Scheme.Modules.Hom.app (gluePushforwardDifferentialHoms sX g N hUV φ ψ hcompat hcover) V s =
      openModuleHomApp ((pushforward g).obj sX.kaehler) N V V ψ le_rfl s := by
  letI := affineChart_pushforward_originalDifferential_isIso_fromTildeΓ sX g (U ⊓ V) hUV
  exact glueModuleHomsOfAffineOverlap_top_right ((pushforward g).obj sX.kaehler) N
    hUV φ ψ hcompat hcover s

end VasiuICM
#print axioms VasiuICM.gluePushforwardDifferentialHoms
#print axioms VasiuICM.gluePushforwardDifferentialHoms_top_left
#print axioms VasiuICM.gluePushforwardDifferentialHoms_top_right
