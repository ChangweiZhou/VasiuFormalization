import RequestProject.Vasiu.UniformTrisectionData

/-!
# Uniform trisection: the tangent slope at `P'`

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Kernel-checked identities in the tower of
`UniformTrisectionData`; one module per check group keeps kernel memory bounded.
-/

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm

noncomputable section

local infixl:65 " +' " => o5.add
local infixl:70 " *' " => o5.mul

/-- The tangent-slope numerator at `P'` over the denominator `D(R)`. -/
def Mmu : E5 := [[[[[0,1,0,0,-1],[]],[[],[]],[[],[]],[[0,-3],[]],[[1],[]]],[[[-1,0,0,1],[]],[[0,0,-3],[]],[[0,1],[]],[[1],[]]],[[[],[]],[[0,2],[]],[[1],[]]]],[[[[],[1,0,0,-1]],[[],[]],[[],[]],[[-1],[-2]]],[[[],[]],[[],[0,-3]],[[1],[]]],[[[],[]],[[-1],[]]]],[[[[0,0,-1,0,0,1],[0,0,-1,0,0,1]],[[],[0,3,0,0,-3]],[[3,0,0,-3],[1,0,0,-1]],[[0,0,1],[0,0,2]],[[0,-1],[0,-3]],[[-4],[-2]]],[[[0,1,0,0,-1],[]],[[-2,0,0,5],[-2,0,0,5]],[[0,0,1],[0,0,-9]],[[0,-10],[0,-3]],[[2],[4]]],[[[],[1,0,0,-1]],[[0,0,-4],[]],[[0,5],[0,6]],[[2],[-2]]]]]
/-- `D(R) = 2Y(R) + A₁X(R) + A₃`. -/
def DR : E5 := k5 [2] *' YR +' A1 *' XR +' A3

/-- `Mμ · D(P') = (3X'² - A₁Y') · D(R)`. -/
theorem check_slope : o5.isZero (sub5 (Mmu *' (k5 [2] *' Yp +' A1 *' Xp +' A3))
    ((k5 [3] *' Xp *' Xp +' k5 [-1] *' A1 *' Yp) *' DR)) = true := by
  decide +kernel

end

end UniformTrisection
end VasiuICM
