import WangEight.PackedCritical

namespace WangEight.FiniteCube

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checks14 : critCheck 14 = true := by
  unfold critCheck
  iterate 3 (all_goals apply split_check)
  all_goals decide +kernel

theorem checks15 : critCheck 15 = true := by
  unfold critCheck
  iterate 4 (all_goals apply split_check)
  all_goals decide +kernel

theorem checks16 : critCheck 16 = true := by
  unfold critCheck
  iterate 5 (all_goals apply split_check)
  all_goals decide +kernel

end WangEight.FiniteCube
