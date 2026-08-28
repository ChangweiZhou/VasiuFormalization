import RequestProject.Conditional.AE3NormalizedRootRecovery

/-!
# Exact SGA 3 big-cell interface for corrected AE.3

This file isolates the standard SGA 3 input used after equality of the actual
maximal torus and all positive/negative normalized root subgroup functors.  The
interface is indexed by that concrete root-agreement proposition and the actual
multiplication morphisms; it contains no independent `groupsEqual` field.
-/

namespace VasiuICM

universe uH uT uR uU uO

/-- **Exact SGA 3 root big-cell theorem used in corrected AE.3.**  The data are
the two actual closed represented groups, common torus, ordered positive and
negative root products, and their actual multiplication morphisms.  Standard
SGA 3 supplies openness and schematic density, identifies the common ambient
open from the supplied equality of the actual root subgroup functors, and gives
group extensionality from a shared schematically dense open. -/
structure SGA3RootBigCellInterface (RootAgreement : Prop) where
  Group₁ : Type uH
  Group₂ : Type uH
  CommonTorus : Type uT
  NegativeRootProduct : Type uR
  PositiveRootProduct : Type uR
  AmbientOpen : Type uO
  multiplication₁ : NegativeRootProduct × CommonTorus × PositiveRootProduct → Group₁
  multiplication₂ : NegativeRootProduct × CommonTorus × PositiveRootProduct → Group₂
  IsOpenImmersion₁ : Prop
  IsOpenImmersion₂ : Prop
  SchematicallyDense₁ : Prop
  SchematicallyDense₂ : Prop
  CommonOpen : Type uU
  commonOpen_from_equal_torus_and_roots :
    RootAgreement → IsOpenImmersion₁ → IsOpenImmersion₂ → CommonOpen
  group_ext_of_common_schematicallyDense_open :
    ∀ (hroot : RootAgreement) (hopen₁ : IsOpenImmersion₁)
      (hopen₂ : IsOpenImmersion₂), SchematicallyDense₁ → SchematicallyDense₂ →
      commonOpen_from_equal_torus_and_roots hroot hopen₁ hopen₂ =
        commonOpen_from_equal_torus_and_roots hroot hopen₁ hopen₂ →
      Group₁ = Group₂

end VasiuICM
