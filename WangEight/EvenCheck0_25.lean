import WangEight.EvenReplay
namespace WangEight.Even
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem checked_0_25 : checkLength 0 25 = true := by decide +kernel
end WangEight.Even
