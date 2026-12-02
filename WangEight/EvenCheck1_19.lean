import WangEight.EvenReplay
namespace WangEight.Even
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem checked_1_19 : checkLength 1 19 = true := by decide +kernel
end WangEight.Even
