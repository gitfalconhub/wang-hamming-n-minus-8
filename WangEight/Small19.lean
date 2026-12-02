import WangEight.PackedCritical

namespace WangEight.FiniteCube

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checks19 : critCheck 19 = true := by
  unfold critCheck
  iterate 8 (all_goals apply split_check)
  all_goals decide +kernel

end WangEight.FiniteCube
