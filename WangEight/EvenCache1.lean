import WangEight.EvenCache

namespace WangEight.Even

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_1_1 : cacheTest 1 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_1_2 : cacheTest 1 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_1_3 : cacheTest 1 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_1_4 : cacheTest 1 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_1_5 : cacheTest 1 5 = true := by decide +kernel

end WangEight.Even
