import RequestProject.Vasiu.ModularCurveReflexField

namespace VasiuICM
namespace ModularCurveShimura
noncomputable abbrev adjointReflexField : ReflexNumberField :=
  ModularCurveCocharacter.reflexField

theorem adjointReflexField_eq_rat :
    adjointReflexField = ReflexNumberField.rat :=
  ModularCurveCocharacter.reflexField_eq_rat

end ModularCurveShimura
end VasiuICM
