import WangEight.Small21Core

namespace WangEight.Small21Core

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem part7 : explore 17 (right (right (right (left initial)))) = true := by
  iterate 7 (all_goals apply split)
  all_goals decide +kernel

end WangEight.Small21Core
