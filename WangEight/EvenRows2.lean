import WangEight.EvenRows

namespace WangEight.Even

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem short_reflection_2 :
    (sparseRows 2 7 (shortBudget 2)).all (checkRow 2) = true := by decide +kernel

end WangEight.Even
