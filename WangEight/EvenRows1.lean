import WangEight.EvenRows

namespace WangEight.Even

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem short_reflection_1 :
    (sparseRows 1 7 (shortBudget 1)).all (checkRow 1) = true := by decide +kernel

end WangEight.Even
