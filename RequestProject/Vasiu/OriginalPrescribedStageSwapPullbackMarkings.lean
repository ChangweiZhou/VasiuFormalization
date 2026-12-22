import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackOrigin
import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackFirst
import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackSecond
import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackIntrinsicFirst
import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackIntrinsicSecond

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual swap-pullback readbacks, checked as independent bounded leaves. -/
