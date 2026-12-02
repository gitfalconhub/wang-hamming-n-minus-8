import WangEight.EvenRows

namespace WangEight.Even

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem short_reflection_0 :
    (sparseRows 0 7 (shortBudget 0)).all (checkRow 0) = true := by decide +kernel

end WangEight.Even
