import WangEight.EvenCache

namespace WangEight.Even

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_0_1 : cacheTest 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_0_2 : cacheTest 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_0_3 : cacheTest 0 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_0_4 : cacheTest 0 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_0_5 : cacheTest 0 5 = true := by decide +kernel

end WangEight.Even
