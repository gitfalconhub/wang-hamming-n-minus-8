import WangEight.Small22Core

namespace WangEight.Small22Core
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem part15 : explore 17 (right (right (right (right (left initial)))))=true := by
  iterate 7 (all_goals apply split)
  all_goals decide +kernel

end WangEight.Small22Core
