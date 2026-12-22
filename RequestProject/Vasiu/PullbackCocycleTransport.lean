import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {U V U' V' X Y : Scheme.{u}}
theorem pullback_cocycle_transport
    (iU : U ⟶ X) (iV : V ⟶ X) (iU' : U' ⟶ X) (iV' : V' ⟶ X)
    (a : U' ⟶ U) (b : V' ⟶ V) (ha : a ≫ iU = iU') (hb : b ≫ iV = iV')
    (f : U ⟶ Y) (g : V ⟶ Y)
    (h : pullback.fst iU iV ≫ f = pullback.snd iU iV ≫ g) :
    pullback.fst iU' iV' ≫ a ≫ f = pullback.snd iU' iV' ≫ b ≫ g := by
  let m := pullback.map iU' iV' iU iV a b (𝟙 X)
    (by simpa only [Category.comp_id] using! ha.symm)
    (by simpa only [Category.comp_id] using! hb.symm)
  have hh := congrArg (fun k => m ≫ k) h
  simpa only [m, pullback.map, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc] using! hh

theorem pullback_cocycle_self (iU : U ⟶ X) [Mono iU] (f : U ⟶ Y) :
    pullback.fst iU iU ≫ f = pullback.snd iU iU ≫ f := by
  have h : pullback.fst iU iU = pullback.snd iU iU :=
    (cancel_mono iU).mp (pullback.condition (f := iU) (g := iU))
  rw [h]

theorem pullback_cocycle_symm (iU : U ⟶ X) (iV : V ⟶ X)
    (f : U ⟶ Y) (g : V ⟶ Y)
    (h : pullback.fst iU iV ≫ f = pullback.snd iU iV ≫ g) :
    pullback.fst iV iU ≫ g = pullback.snd iV iU ≫ f := by
  have hh := congrArg (fun k => (pullbackSymmetry iV iU).hom ≫ k) h.symm
  simpa only [pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSymmetry_hom_comp_snd_assoc] using hh
end VasiuICM
#print axioms VasiuICM.pullback_cocycle_transport
