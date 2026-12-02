import WangEight.EvenReplay
namespace WangEight.Even
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem checked_0_14 : checkLength 0 14 = true := by decide +kernel
end WangEight.Even
