import WangEight.OddCapCuts
namespace WangEight.Odd
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem checked_1_000 : cutCheck 1 1 false false false := by decide +kernel
private theorem checked_1_001 : cutCheck 1 1 false false true := by decide +kernel
private theorem checked_1_010 : cutCheck 1 1 false true false := by decide +kernel
private theorem checked_1_011 : cutCheck 1 1 false true true := by decide +kernel
private theorem checked_1_100 : cutCheck 1 1 true false false := by decide +kernel
private theorem checked_1_101 : cutCheck 1 1 true false true := by decide +kernel
private theorem checked_1_110 : cutCheck 1 1 true true false := by decide +kernel
private theorem checked_1_111 : cutCheck 1 1 true true true := by decide +kernel
theorem blob_1_1 : blobCheck 1 1 := by
  intro a c d
  cases a <;> cases c <;> cases d
  · exact checked_1_000
  · exact checked_1_001
  · exact checked_1_010
  · exact checked_1_011
  · exact checked_1_100
  · exact checked_1_101
  · exact checked_1_110
  · exact checked_1_111
private theorem checked_2_000 : cutCheck 1 2 false false false := by decide +kernel
private theorem checked_2_001 : cutCheck 1 2 false false true := by decide +kernel
private theorem checked_2_010 : cutCheck 1 2 false true false := by decide +kernel
private theorem checked_2_011 : cutCheck 1 2 false true true := by decide +kernel
private theorem checked_2_100 : cutCheck 1 2 true false false := by decide +kernel
private theorem checked_2_101 : cutCheck 1 2 true false true := by decide +kernel
private theorem checked_2_110 : cutCheck 1 2 true true false := by decide +kernel
private theorem checked_2_111 : cutCheck 1 2 true true true := by decide +kernel
theorem blob_1_2 : blobCheck 1 2 := by
  intro a c d
  cases a <;> cases c <;> cases d
  · exact checked_2_000
  · exact checked_2_001
  · exact checked_2_010
  · exact checked_2_011
  · exact checked_2_100
  · exact checked_2_101
  · exact checked_2_110
  · exact checked_2_111
private theorem checked_3_000 : cutCheck 1 3 false false false := by decide +kernel
private theorem checked_3_001 : cutCheck 1 3 false false true := by decide +kernel
private theorem checked_3_010 : cutCheck 1 3 false true false := by decide +kernel
private theorem checked_3_011 : cutCheck 1 3 false true true := by decide +kernel
private theorem checked_3_100 : cutCheck 1 3 true false false := by decide +kernel
private theorem checked_3_101 : cutCheck 1 3 true false true := by decide +kernel
private theorem checked_3_110 : cutCheck 1 3 true true false := by decide +kernel
private theorem checked_3_111 : cutCheck 1 3 true true true := by decide +kernel
theorem blob_1_3 : blobCheck 1 3 := by
  intro a c d
  cases a <;> cases c <;> cases d
  · exact checked_3_000
  · exact checked_3_001
  · exact checked_3_010
  · exact checked_3_011
  · exact checked_3_100
  · exact checked_3_101
  · exact checked_3_110
  · exact checked_3_111
private theorem checked_4_000 : cutCheck 1 4 false false false := by decide +kernel
private theorem checked_4_001 : cutCheck 1 4 false false true := by decide +kernel
private theorem checked_4_010 : cutCheck 1 4 false true false := by decide +kernel
private theorem checked_4_011 : cutCheck 1 4 false true true := by decide +kernel
private theorem checked_4_100 : cutCheck 1 4 true false false := by decide +kernel
private theorem checked_4_101 : cutCheck 1 4 true false true := by decide +kernel
private theorem checked_4_110 : cutCheck 1 4 true true false := by decide +kernel
private theorem checked_4_111 : cutCheck 1 4 true true true := by decide +kernel
theorem blob_1_4 : blobCheck 1 4 := by
  intro a c d
  cases a <;> cases c <;> cases d
  · exact checked_4_000
  · exact checked_4_001
  · exact checked_4_010
  · exact checked_4_011
  · exact checked_4_100
  · exact checked_4_101
  · exact checked_4_110
  · exact checked_4_111
private theorem checked_5_000 : cutCheck 1 5 false false false := by decide +kernel
private theorem checked_5_001 : cutCheck 1 5 false false true := by decide +kernel
private theorem checked_5_010 : cutCheck 1 5 false true false := by decide +kernel
private theorem checked_5_011 : cutCheck 1 5 false true true := by decide +kernel
private theorem checked_5_100 : cutCheck 1 5 true false false := by decide +kernel
private theorem checked_5_101 : cutCheck 1 5 true false true := by decide +kernel
private theorem checked_5_110 : cutCheck 1 5 true true false := by decide +kernel
private theorem checked_5_111 : cutCheck 1 5 true true true := by decide +kernel
theorem blob_1_5 : blobCheck 1 5 := by
  intro a c d
  cases a <;> cases c <;> cases d
  · exact checked_5_000
  · exact checked_5_001
  · exact checked_5_010
  · exact checked_5_011
  · exact checked_5_100
  · exact checked_5_101
  · exact checked_5_110
  · exact checked_5_111
end WangEight.Odd
