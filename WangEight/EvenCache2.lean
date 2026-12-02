import WangEight.EvenCache

namespace WangEight.Even

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_2_1 : cacheTest 2 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_2_2 : cacheTest 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_2_3 : cacheTest 2 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_2_4 : cacheTest 2 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem cache_2_5 : cacheTest 2 5 = true := by decide +kernel

end WangEight.Even
