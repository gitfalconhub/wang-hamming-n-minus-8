import WangEight.EvenQuick
namespace WangEight.Even

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_0 : slice 1 12 [0,0,0]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_1 : slice 1 12 [0,0,1]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_2 : slice 1 12 [0,1,0]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_3 : slice 1 12 [0,1,1]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_4 : slice 1 12 [1,0,0]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_5 : slice 1 12 [1,0,1]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_6 : slice 1 12 [1,1,0]=true := by
  rw [slice_eq_quick]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem slice_7 : slice 1 12 [1,1,1]=true := by
  rw [slice_eq_quick]
  decide +kernel

theorem checked_1_12 : checkLength 1 12 = true := by
  apply from_slices
  intro p hp
  change p∈[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h <;> subst p
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7

end WangEight.Even
