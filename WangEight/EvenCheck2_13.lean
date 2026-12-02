import WangEight.EvenReplay
namespace WangEight.Even
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem checked_2_13 : checkLength 2 13 = true := by decide +kernel
end WangEight.Even
