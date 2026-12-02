import WangEight.OddBridgeDefs

namespace WangEight.Odd
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem row_0_0_0 : bandFirst 0 13 (bits7 false false false false false false false) 0 0 = true := by decide +kernel
private theorem row_0_0_1 : bandFirst 0 13 (bits7 false false false false false false false) 0 1 = true := by decide +kernel
private theorem row_0_0_2 : bandFirst 0 13 (bits7 false false false false false false false) 0 2 = true := by decide +kernel
private theorem row_0_0_3 : bandFirst 0 13 (bits7 false false false false false false false) 0 3 = true := by decide +kernel
private theorem row_0_0 : sector 0 13 (bits7 false false false false false false false) 0 = true := by
  apply sector_of_first
  intro t
  fin_cases t
  · exact row_0_0_0
  · exact row_0_0_1
  · exact row_0_0_2
  · exact row_0_0_3
private theorem row_0_1_0 : bandFirst 0 13 (bits7 false false false false false false false) 1 0 = true := by decide +kernel
private theorem row_0_1_1 : bandFirst 0 13 (bits7 false false false false false false false) 1 1 = true := by decide +kernel
private theorem row_0_1_2 : bandFirst 0 13 (bits7 false false false false false false false) 1 2 = true := by decide +kernel
private theorem row_0_1_3 : bandFirst 0 13 (bits7 false false false false false false false) 1 3 = true := by decide +kernel
private theorem row_0_1 : sector 0 13 (bits7 false false false false false false false) 1 = true := by
  apply sector_of_first
  intro t
  fin_cases t
  · exact row_0_1_0
  · exact row_0_1_1
  · exact row_0_1_2
  · exact row_0_1_3
private theorem row_64_0 : sector 0 13 (bits7 false false false false false false true) 0 = true := by decide +kernel
private theorem row_64_1 : sector 0 13 (bits7 false false false false false false true) 1 = true := by decide +kernel
private theorem row_32_0 : sector 0 13 (bits7 false false false false false true false) 0 = true := by decide +kernel
private theorem row_32_1 : sector 0 13 (bits7 false false false false false true false) 1 = true := by decide +kernel
private theorem row_96_0 : sector 0 13 (bits7 false false false false false true true) 0 = true := by decide +kernel
private theorem row_96_1 : sector 0 13 (bits7 false false false false false true true) 1 = true := by decide +kernel
private theorem row_16_0 : sector 0 13 (bits7 false false false false true false false) 0 = true := by decide +kernel
private theorem row_16_1 : sector 0 13 (bits7 false false false false true false false) 1 = true := by decide +kernel
private theorem row_80_0 : sector 0 13 (bits7 false false false false true false true) 0 = true := by decide +kernel
private theorem row_80_1 : sector 0 13 (bits7 false false false false true false true) 1 = true := by decide +kernel
private theorem row_48_0 : sector 0 13 (bits7 false false false false true true false) 0 = true := by decide +kernel
private theorem row_48_1 : sector 0 13 (bits7 false false false false true true false) 1 = true := by decide +kernel
private theorem row_112_0 : sector 0 13 (bits7 false false false false true true true) 0 = true := by decide +kernel
private theorem row_112_1 : sector 0 13 (bits7 false false false false true true true) 1 = true := by decide +kernel
private theorem row_8_0 : sector 0 13 (bits7 false false false true false false false) 0 = true := by decide +kernel
private theorem row_8_1 : sector 0 13 (bits7 false false false true false false false) 1 = true := by decide +kernel
private theorem row_72_0 : sector 0 13 (bits7 false false false true false false true) 0 = true := by decide +kernel
private theorem row_72_1 : sector 0 13 (bits7 false false false true false false true) 1 = true := by decide +kernel
private theorem row_40_0 : sector 0 13 (bits7 false false false true false true false) 0 = true := by decide +kernel
private theorem row_40_1 : sector 0 13 (bits7 false false false true false true false) 1 = true := by decide +kernel
private theorem row_104_0 : sector 0 13 (bits7 false false false true false true true) 0 = true := by decide +kernel
private theorem row_104_1 : sector 0 13 (bits7 false false false true false true true) 1 = true := by decide +kernel
private theorem row_24_0 : sector 0 13 (bits7 false false false true true false false) 0 = true := by decide +kernel
private theorem row_24_1 : sector 0 13 (bits7 false false false true true false false) 1 = true := by decide +kernel
private theorem row_88_0 : sector 0 13 (bits7 false false false true true false true) 0 = true := by decide +kernel
private theorem row_88_1 : sector 0 13 (bits7 false false false true true false true) 1 = true := by decide +kernel
private theorem row_56_0 : sector 0 13 (bits7 false false false true true true false) 0 = true := by decide +kernel
private theorem row_56_1 : sector 0 13 (bits7 false false false true true true false) 1 = true := by decide +kernel
private theorem row_120_0 : sector 0 13 (bits7 false false false true true true true) 0 = true := by decide +kernel
private theorem row_120_1 : sector 0 13 (bits7 false false false true true true true) 1 = true := by decide +kernel
private theorem row_4_0 : sector 0 13 (bits7 false false true false false false false) 0 = true := by decide +kernel
private theorem row_4_1 : sector 0 13 (bits7 false false true false false false false) 1 = true := by decide +kernel
private theorem row_68_0 : sector 0 13 (bits7 false false true false false false true) 0 = true := by decide +kernel
private theorem row_68_1 : sector 0 13 (bits7 false false true false false false true) 1 = true := by decide +kernel
private theorem row_36_0 : sector 0 13 (bits7 false false true false false true false) 0 = true := by decide +kernel
private theorem row_36_1 : sector 0 13 (bits7 false false true false false true false) 1 = true := by decide +kernel
private theorem row_100_0 : sector 0 13 (bits7 false false true false false true true) 0 = true := by decide +kernel
private theorem row_100_1 : sector 0 13 (bits7 false false true false false true true) 1 = true := by decide +kernel
private theorem row_20_0 : sector 0 13 (bits7 false false true false true false false) 0 = true := by decide +kernel
private theorem row_20_1 : sector 0 13 (bits7 false false true false true false false) 1 = true := by decide +kernel
private theorem row_84_0 : sector 0 13 (bits7 false false true false true false true) 0 = true := by decide +kernel
private theorem row_84_1 : sector 0 13 (bits7 false false true false true false true) 1 = true := by decide +kernel
private theorem row_52_0 : sector 0 13 (bits7 false false true false true true false) 0 = true := by decide +kernel
private theorem row_52_1 : sector 0 13 (bits7 false false true false true true false) 1 = true := by decide +kernel
private theorem row_116_0 : sector 0 13 (bits7 false false true false true true true) 0 = true := by decide +kernel
private theorem row_116_1 : sector 0 13 (bits7 false false true false true true true) 1 = true := by decide +kernel
private theorem row_12_0 : sector 0 13 (bits7 false false true true false false false) 0 = true := by decide +kernel
private theorem row_12_1 : sector 0 13 (bits7 false false true true false false false) 1 = true := by decide +kernel
private theorem row_76_0 : sector 0 13 (bits7 false false true true false false true) 0 = true := by decide +kernel
private theorem row_76_1 : sector 0 13 (bits7 false false true true false false true) 1 = true := by decide +kernel
private theorem row_44_0 : sector 0 13 (bits7 false false true true false true false) 0 = true := by decide +kernel
private theorem row_44_1 : sector 0 13 (bits7 false false true true false true false) 1 = true := by decide +kernel
private theorem row_108_0 : sector 0 13 (bits7 false false true true false true true) 0 = true := by decide +kernel
private theorem row_108_1 : sector 0 13 (bits7 false false true true false true true) 1 = true := by decide +kernel
private theorem row_28_0 : sector 0 13 (bits7 false false true true true false false) 0 = true := by decide +kernel
private theorem row_28_1 : sector 0 13 (bits7 false false true true true false false) 1 = true := by decide +kernel
private theorem row_92_0 : sector 0 13 (bits7 false false true true true false true) 0 = true := by decide +kernel
private theorem row_92_1 : sector 0 13 (bits7 false false true true true false true) 1 = true := by decide +kernel
private theorem row_60_0 : sector 0 13 (bits7 false false true true true true false) 0 = true := by decide +kernel
private theorem row_60_1 : sector 0 13 (bits7 false false true true true true false) 1 = true := by decide +kernel
private theorem row_124_0 : sector 0 13 (bits7 false false true true true true true) 0 = true := by decide +kernel
private theorem row_124_1 : sector 0 13 (bits7 false false true true true true true) 1 = true := by decide +kernel
private theorem row_2_0 : sector 0 13 (bits7 false true false false false false false) 0 = true := by decide +kernel
private theorem row_2_1 : sector 0 13 (bits7 false true false false false false false) 1 = true := by decide +kernel
private theorem row_66_0 : sector 0 13 (bits7 false true false false false false true) 0 = true := by decide +kernel
private theorem row_66_1 : sector 0 13 (bits7 false true false false false false true) 1 = true := by decide +kernel
private theorem row_34_0 : sector 0 13 (bits7 false true false false false true false) 0 = true := by decide +kernel
private theorem row_34_1 : sector 0 13 (bits7 false true false false false true false) 1 = true := by decide +kernel
private theorem row_98_0 : sector 0 13 (bits7 false true false false false true true) 0 = true := by decide +kernel
private theorem row_98_1 : sector 0 13 (bits7 false true false false false true true) 1 = true := by decide +kernel
private theorem row_18_0 : sector 0 13 (bits7 false true false false true false false) 0 = true := by decide +kernel
private theorem row_18_1 : sector 0 13 (bits7 false true false false true false false) 1 = true := by decide +kernel
private theorem row_82_0 : sector 0 13 (bits7 false true false false true false true) 0 = true := by decide +kernel
private theorem row_82_1 : sector 0 13 (bits7 false true false false true false true) 1 = true := by decide +kernel
private theorem row_50_0 : sector 0 13 (bits7 false true false false true true false) 0 = true := by decide +kernel
private theorem row_50_1 : sector 0 13 (bits7 false true false false true true false) 1 = true := by decide +kernel
private theorem row_114_0 : sector 0 13 (bits7 false true false false true true true) 0 = true := by decide +kernel
private theorem row_114_1 : sector 0 13 (bits7 false true false false true true true) 1 = true := by decide +kernel
private theorem row_10_0 : sector 0 13 (bits7 false true false true false false false) 0 = true := by decide +kernel
private theorem row_10_1 : sector 0 13 (bits7 false true false true false false false) 1 = true := by decide +kernel
private theorem row_74_0 : sector 0 13 (bits7 false true false true false false true) 0 = true := by decide +kernel
private theorem row_74_1 : sector 0 13 (bits7 false true false true false false true) 1 = true := by decide +kernel
private theorem row_42_0 : sector 0 13 (bits7 false true false true false true false) 0 = true := by decide +kernel
private theorem row_42_1 : sector 0 13 (bits7 false true false true false true false) 1 = true := by decide +kernel
private theorem row_106_0 : sector 0 13 (bits7 false true false true false true true) 0 = true := by decide +kernel
private theorem row_106_1 : sector 0 13 (bits7 false true false true false true true) 1 = true := by decide +kernel
private theorem row_26_0 : sector 0 13 (bits7 false true false true true false false) 0 = true := by decide +kernel
private theorem row_26_1 : sector 0 13 (bits7 false true false true true false false) 1 = true := by decide +kernel
private theorem row_90_0 : sector 0 13 (bits7 false true false true true false true) 0 = true := by decide +kernel
private theorem row_90_1 : sector 0 13 (bits7 false true false true true false true) 1 = true := by decide +kernel
private theorem row_58_0 : sector 0 13 (bits7 false true false true true true false) 0 = true := by decide +kernel
private theorem row_58_1 : sector 0 13 (bits7 false true false true true true false) 1 = true := by decide +kernel
private theorem row_122_0 : sector 0 13 (bits7 false true false true true true true) 0 = true := by decide +kernel
private theorem row_122_1 : sector 0 13 (bits7 false true false true true true true) 1 = true := by decide +kernel
private theorem row_6_0 : sector 0 13 (bits7 false true true false false false false) 0 = true := by decide +kernel
private theorem row_6_1 : sector 0 13 (bits7 false true true false false false false) 1 = true := by decide +kernel
private theorem row_70_0 : sector 0 13 (bits7 false true true false false false true) 0 = true := by decide +kernel
private theorem row_70_1 : sector 0 13 (bits7 false true true false false false true) 1 = true := by decide +kernel
private theorem row_38_0 : sector 0 13 (bits7 false true true false false true false) 0 = true := by decide +kernel
private theorem row_38_1 : sector 0 13 (bits7 false true true false false true false) 1 = true := by decide +kernel
private theorem row_102_0 : sector 0 13 (bits7 false true true false false true true) 0 = true := by decide +kernel
private theorem row_102_1 : sector 0 13 (bits7 false true true false false true true) 1 = true := by decide +kernel
private theorem row_22_0 : sector 0 13 (bits7 false true true false true false false) 0 = true := by decide +kernel
private theorem row_22_1 : sector 0 13 (bits7 false true true false true false false) 1 = true := by decide +kernel
private theorem row_86_0 : sector 0 13 (bits7 false true true false true false true) 0 = true := by decide +kernel
private theorem row_86_1 : sector 0 13 (bits7 false true true false true false true) 1 = true := by decide +kernel
private theorem row_54_0 : sector 0 13 (bits7 false true true false true true false) 0 = true := by decide +kernel
private theorem row_54_1 : sector 0 13 (bits7 false true true false true true false) 1 = true := by decide +kernel
private theorem row_118_0 : sector 0 13 (bits7 false true true false true true true) 0 = true := by decide +kernel
private theorem row_118_1 : sector 0 13 (bits7 false true true false true true true) 1 = true := by decide +kernel
private theorem row_14_0 : sector 0 13 (bits7 false true true true false false false) 0 = true := by decide +kernel
private theorem row_14_1 : sector 0 13 (bits7 false true true true false false false) 1 = true := by decide +kernel
private theorem row_78_0 : sector 0 13 (bits7 false true true true false false true) 0 = true := by decide +kernel
private theorem row_78_1 : sector 0 13 (bits7 false true true true false false true) 1 = true := by decide +kernel
private theorem row_46_0 : sector 0 13 (bits7 false true true true false true false) 0 = true := by decide +kernel
private theorem row_46_1 : sector 0 13 (bits7 false true true true false true false) 1 = true := by decide +kernel
private theorem row_110_0 : sector 0 13 (bits7 false true true true false true true) 0 = true := by decide +kernel
private theorem row_110_1 : sector 0 13 (bits7 false true true true false true true) 1 = true := by decide +kernel
private theorem row_30_0 : sector 0 13 (bits7 false true true true true false false) 0 = true := by decide +kernel
private theorem row_30_1 : sector 0 13 (bits7 false true true true true false false) 1 = true := by decide +kernel
private theorem row_94_0 : sector 0 13 (bits7 false true true true true false true) 0 = true := by decide +kernel
private theorem row_94_1 : sector 0 13 (bits7 false true true true true false true) 1 = true := by decide +kernel
private theorem row_62_0 : sector 0 13 (bits7 false true true true true true false) 0 = true := by decide +kernel
private theorem row_62_1 : sector 0 13 (bits7 false true true true true true false) 1 = true := by decide +kernel
private theorem row_126_0 : sector 0 13 (bits7 false true true true true true true) 0 = true := by decide +kernel
private theorem row_126_1 : sector 0 13 (bits7 false true true true true true true) 1 = true := by decide +kernel
private theorem row_1_0 : sector 0 13 (bits7 true false false false false false false) 0 = true := by decide +kernel
private theorem row_1_1 : sector 0 13 (bits7 true false false false false false false) 1 = true := by decide +kernel
private theorem row_65_0 : sector 0 13 (bits7 true false false false false false true) 0 = true := by decide +kernel
private theorem row_65_1 : sector 0 13 (bits7 true false false false false false true) 1 = true := by decide +kernel
private theorem row_33_0 : sector 0 13 (bits7 true false false false false true false) 0 = true := by decide +kernel
private theorem row_33_1 : sector 0 13 (bits7 true false false false false true false) 1 = true := by decide +kernel
private theorem row_97_0 : sector 0 13 (bits7 true false false false false true true) 0 = true := by decide +kernel
private theorem row_97_1 : sector 0 13 (bits7 true false false false false true true) 1 = true := by decide +kernel
private theorem row_17_0 : sector 0 13 (bits7 true false false false true false false) 0 = true := by decide +kernel
private theorem row_17_1 : sector 0 13 (bits7 true false false false true false false) 1 = true := by decide +kernel
private theorem row_81_0 : sector 0 13 (bits7 true false false false true false true) 0 = true := by decide +kernel
private theorem row_81_1 : sector 0 13 (bits7 true false false false true false true) 1 = true := by decide +kernel
private theorem row_49_0 : sector 0 13 (bits7 true false false false true true false) 0 = true := by decide +kernel
private theorem row_49_1 : sector 0 13 (bits7 true false false false true true false) 1 = true := by decide +kernel
private theorem row_113_0 : sector 0 13 (bits7 true false false false true true true) 0 = true := by decide +kernel
private theorem row_113_1 : sector 0 13 (bits7 true false false false true true true) 1 = true := by decide +kernel
private theorem row_9_0 : sector 0 13 (bits7 true false false true false false false) 0 = true := by decide +kernel
private theorem row_9_1 : sector 0 13 (bits7 true false false true false false false) 1 = true := by decide +kernel
private theorem row_73_0 : sector 0 13 (bits7 true false false true false false true) 0 = true := by decide +kernel
private theorem row_73_1 : sector 0 13 (bits7 true false false true false false true) 1 = true := by decide +kernel
private theorem row_41_0 : sector 0 13 (bits7 true false false true false true false) 0 = true := by decide +kernel
private theorem row_41_1 : sector 0 13 (bits7 true false false true false true false) 1 = true := by decide +kernel
private theorem row_105_0 : sector 0 13 (bits7 true false false true false true true) 0 = true := by decide +kernel
private theorem row_105_1 : sector 0 13 (bits7 true false false true false true true) 1 = true := by decide +kernel
private theorem row_25_0 : sector 0 13 (bits7 true false false true true false false) 0 = true := by decide +kernel
private theorem row_25_1 : sector 0 13 (bits7 true false false true true false false) 1 = true := by decide +kernel
private theorem row_89_0 : sector 0 13 (bits7 true false false true true false true) 0 = true := by decide +kernel
private theorem row_89_1 : sector 0 13 (bits7 true false false true true false true) 1 = true := by decide +kernel
private theorem row_57_0 : sector 0 13 (bits7 true false false true true true false) 0 = true := by decide +kernel
private theorem row_57_1 : sector 0 13 (bits7 true false false true true true false) 1 = true := by decide +kernel
private theorem row_121_0 : sector 0 13 (bits7 true false false true true true true) 0 = true := by decide +kernel
private theorem row_121_1 : sector 0 13 (bits7 true false false true true true true) 1 = true := by decide +kernel
private theorem row_5_0 : sector 0 13 (bits7 true false true false false false false) 0 = true := by decide +kernel
private theorem row_5_1 : sector 0 13 (bits7 true false true false false false false) 1 = true := by decide +kernel
private theorem row_69_0 : sector 0 13 (bits7 true false true false false false true) 0 = true := by decide +kernel
private theorem row_69_1 : sector 0 13 (bits7 true false true false false false true) 1 = true := by decide +kernel
private theorem row_37_0 : sector 0 13 (bits7 true false true false false true false) 0 = true := by decide +kernel
private theorem row_37_1 : sector 0 13 (bits7 true false true false false true false) 1 = true := by decide +kernel
private theorem row_101_0 : sector 0 13 (bits7 true false true false false true true) 0 = true := by decide +kernel
private theorem row_101_1 : sector 0 13 (bits7 true false true false false true true) 1 = true := by decide +kernel
private theorem row_21_0 : sector 0 13 (bits7 true false true false true false false) 0 = true := by decide +kernel
private theorem row_21_1 : sector 0 13 (bits7 true false true false true false false) 1 = true := by decide +kernel
private theorem row_85_0 : sector 0 13 (bits7 true false true false true false true) 0 = true := by decide +kernel
private theorem row_85_1 : sector 0 13 (bits7 true false true false true false true) 1 = true := by decide +kernel
private theorem row_53_0 : sector 0 13 (bits7 true false true false true true false) 0 = true := by decide +kernel
private theorem row_53_1 : sector 0 13 (bits7 true false true false true true false) 1 = true := by decide +kernel
private theorem row_117_0 : sector 0 13 (bits7 true false true false true true true) 0 = true := by decide +kernel
private theorem row_117_1 : sector 0 13 (bits7 true false true false true true true) 1 = true := by decide +kernel
private theorem row_13_0 : sector 0 13 (bits7 true false true true false false false) 0 = true := by decide +kernel
private theorem row_13_1 : sector 0 13 (bits7 true false true true false false false) 1 = true := by decide +kernel
private theorem row_77_0 : sector 0 13 (bits7 true false true true false false true) 0 = true := by decide +kernel
private theorem row_77_1 : sector 0 13 (bits7 true false true true false false true) 1 = true := by decide +kernel
private theorem row_45_0 : sector 0 13 (bits7 true false true true false true false) 0 = true := by decide +kernel
private theorem row_45_1 : sector 0 13 (bits7 true false true true false true false) 1 = true := by decide +kernel
private theorem row_109_0 : sector 0 13 (bits7 true false true true false true true) 0 = true := by decide +kernel
private theorem row_109_1 : sector 0 13 (bits7 true false true true false true true) 1 = true := by decide +kernel
private theorem row_29_0 : sector 0 13 (bits7 true false true true true false false) 0 = true := by decide +kernel
private theorem row_29_1 : sector 0 13 (bits7 true false true true true false false) 1 = true := by decide +kernel
private theorem row_93_0 : sector 0 13 (bits7 true false true true true false true) 0 = true := by decide +kernel
private theorem row_93_1 : sector 0 13 (bits7 true false true true true false true) 1 = true := by decide +kernel
private theorem row_61_0 : sector 0 13 (bits7 true false true true true true false) 0 = true := by decide +kernel
private theorem row_61_1 : sector 0 13 (bits7 true false true true true true false) 1 = true := by decide +kernel
private theorem row_125_0 : sector 0 13 (bits7 true false true true true true true) 0 = true := by decide +kernel
private theorem row_125_1 : sector 0 13 (bits7 true false true true true true true) 1 = true := by decide +kernel
private theorem row_3_0 : sector 0 13 (bits7 true true false false false false false) 0 = true := by decide +kernel
private theorem row_3_1 : sector 0 13 (bits7 true true false false false false false) 1 = true := by decide +kernel
private theorem row_67_0 : sector 0 13 (bits7 true true false false false false true) 0 = true := by decide +kernel
private theorem row_67_1 : sector 0 13 (bits7 true true false false false false true) 1 = true := by decide +kernel
private theorem row_35_0 : sector 0 13 (bits7 true true false false false true false) 0 = true := by decide +kernel
private theorem row_35_1 : sector 0 13 (bits7 true true false false false true false) 1 = true := by decide +kernel
private theorem row_99_0 : sector 0 13 (bits7 true true false false false true true) 0 = true := by decide +kernel
private theorem row_99_1 : sector 0 13 (bits7 true true false false false true true) 1 = true := by decide +kernel
private theorem row_19_0 : sector 0 13 (bits7 true true false false true false false) 0 = true := by decide +kernel
private theorem row_19_1 : sector 0 13 (bits7 true true false false true false false) 1 = true := by decide +kernel
private theorem row_83_0 : sector 0 13 (bits7 true true false false true false true) 0 = true := by decide +kernel
private theorem row_83_1 : sector 0 13 (bits7 true true false false true false true) 1 = true := by decide +kernel
private theorem row_51_0 : sector 0 13 (bits7 true true false false true true false) 0 = true := by decide +kernel
private theorem row_51_1 : sector 0 13 (bits7 true true false false true true false) 1 = true := by decide +kernel
private theorem row_115_0 : sector 0 13 (bits7 true true false false true true true) 0 = true := by decide +kernel
private theorem row_115_1 : sector 0 13 (bits7 true true false false true true true) 1 = true := by decide +kernel
private theorem row_11_0 : sector 0 13 (bits7 true true false true false false false) 0 = true := by decide +kernel
private theorem row_11_1 : sector 0 13 (bits7 true true false true false false false) 1 = true := by decide +kernel
private theorem row_75_0 : sector 0 13 (bits7 true true false true false false true) 0 = true := by decide +kernel
private theorem row_75_1 : sector 0 13 (bits7 true true false true false false true) 1 = true := by decide +kernel
private theorem row_43_0 : sector 0 13 (bits7 true true false true false true false) 0 = true := by decide +kernel
private theorem row_43_1 : sector 0 13 (bits7 true true false true false true false) 1 = true := by decide +kernel
private theorem row_107_0 : sector 0 13 (bits7 true true false true false true true) 0 = true := by decide +kernel
private theorem row_107_1 : sector 0 13 (bits7 true true false true false true true) 1 = true := by decide +kernel
private theorem row_27_0 : sector 0 13 (bits7 true true false true true false false) 0 = true := by decide +kernel
private theorem row_27_1 : sector 0 13 (bits7 true true false true true false false) 1 = true := by decide +kernel
private theorem row_91_0 : sector 0 13 (bits7 true true false true true false true) 0 = true := by decide +kernel
private theorem row_91_1 : sector 0 13 (bits7 true true false true true false true) 1 = true := by decide +kernel
private theorem row_59_0 : sector 0 13 (bits7 true true false true true true false) 0 = true := by decide +kernel
private theorem row_59_1 : sector 0 13 (bits7 true true false true true true false) 1 = true := by decide +kernel
private theorem row_123_0 : sector 0 13 (bits7 true true false true true true true) 0 = true := by decide +kernel
private theorem row_123_1 : sector 0 13 (bits7 true true false true true true true) 1 = true := by decide +kernel
private theorem row_7_0 : sector 0 13 (bits7 true true true false false false false) 0 = true := by decide +kernel
private theorem row_7_1 : sector 0 13 (bits7 true true true false false false false) 1 = true := by decide +kernel
private theorem row_71_0 : sector 0 13 (bits7 true true true false false false true) 0 = true := by decide +kernel
private theorem row_71_1 : sector 0 13 (bits7 true true true false false false true) 1 = true := by decide +kernel
private theorem row_39_0 : sector 0 13 (bits7 true true true false false true false) 0 = true := by decide +kernel
private theorem row_39_1 : sector 0 13 (bits7 true true true false false true false) 1 = true := by decide +kernel
private theorem row_103_0 : sector 0 13 (bits7 true true true false false true true) 0 = true := by decide +kernel
private theorem row_103_1 : sector 0 13 (bits7 true true true false false true true) 1 = true := by decide +kernel
private theorem row_23_0 : sector 0 13 (bits7 true true true false true false false) 0 = true := by decide +kernel
private theorem row_23_1 : sector 0 13 (bits7 true true true false true false false) 1 = true := by decide +kernel
private theorem row_87_0 : sector 0 13 (bits7 true true true false true false true) 0 = true := by decide +kernel
private theorem row_87_1 : sector 0 13 (bits7 true true true false true false true) 1 = true := by decide +kernel
private theorem row_55_0 : sector 0 13 (bits7 true true true false true true false) 0 = true := by decide +kernel
private theorem row_55_1 : sector 0 13 (bits7 true true true false true true false) 1 = true := by decide +kernel
private theorem row_119_0 : sector 0 13 (bits7 true true true false true true true) 0 = true := by decide +kernel
private theorem row_119_1 : sector 0 13 (bits7 true true true false true true true) 1 = true := by decide +kernel
private theorem row_15_0 : sector 0 13 (bits7 true true true true false false false) 0 = true := by decide +kernel
private theorem row_15_1 : sector 0 13 (bits7 true true true true false false false) 1 = true := by decide +kernel
private theorem row_79_0 : sector 0 13 (bits7 true true true true false false true) 0 = true := by decide +kernel
private theorem row_79_1 : sector 0 13 (bits7 true true true true false false true) 1 = true := by decide +kernel
private theorem row_47_0 : sector 0 13 (bits7 true true true true false true false) 0 = true := by decide +kernel
private theorem row_47_1 : sector 0 13 (bits7 true true true true false true false) 1 = true := by decide +kernel
private theorem row_111_0 : sector 0 13 (bits7 true true true true false true true) 0 = true := by decide +kernel
private theorem row_111_1 : sector 0 13 (bits7 true true true true false true true) 1 = true := by decide +kernel
private theorem row_31_0 : sector 0 13 (bits7 true true true true true false false) 0 = true := by decide +kernel
private theorem row_31_1 : sector 0 13 (bits7 true true true true true false false) 1 = true := by decide +kernel
private theorem row_95_0 : sector 0 13 (bits7 true true true true true false true) 0 = true := by decide +kernel
private theorem row_95_1 : sector 0 13 (bits7 true true true true true false true) 1 = true := by decide +kernel
private theorem row_63_0 : sector 0 13 (bits7 true true true true true true false) 0 = true := by decide +kernel
private theorem row_63_1 : sector 0 13 (bits7 true true true true true true false) 1 = true := by decide +kernel
private theorem row_127_0_0 : bandFirst 0 13 (bits7 true true true true true true true) 0 0 = true := by decide +kernel
private theorem row_127_0_1 : bandFirst 0 13 (bits7 true true true true true true true) 0 1 = true := by decide +kernel
private theorem row_127_0_2 : bandFirst 0 13 (bits7 true true true true true true true) 0 2 = true := by decide +kernel
private theorem row_127_0_3 : bandFirst 0 13 (bits7 true true true true true true true) 0 3 = true := by decide +kernel
private theorem row_127_0 : sector 0 13 (bits7 true true true true true true true) 0 = true := by
  apply sector_of_first
  intro t
  fin_cases t
  · exact row_127_0_0
  · exact row_127_0_1
  · exact row_127_0_2
  · exact row_127_0_3
private theorem row_127_1_0 : bandFirst 0 13 (bits7 true true true true true true true) 1 0 = true := by decide +kernel
private theorem row_127_1_1 : bandFirst 0 13 (bits7 true true true true true true true) 1 1 = true := by decide +kernel
private theorem row_127_1_2 : bandFirst 0 13 (bits7 true true true true true true true) 1 2 = true := by decide +kernel
private theorem row_127_1_3 : bandFirst 0 13 (bits7 true true true true true true true) 1 3 = true := by decide +kernel
private theorem row_127_1 : sector 0 13 (bits7 true true true true true true true) 1 = true := by
  apply sector_of_first
  intro t
  fin_cases t
  · exact row_127_1_0
  · exact row_127_1_1
  · exact row_127_1_2
  · exact row_127_1_3

theorem fixed_0_13 : fixedChecks 0 13 := by
  intro a c d f g j k e
  cases a <;> cases c <;> cases d <;> cases f <;> cases g <;> cases j <;> cases k <;> cases e
  · exact row_0_0
  · exact row_0_1
  · exact row_64_0
  · exact row_64_1
  · exact row_32_0
  · exact row_32_1
  · exact row_96_0
  · exact row_96_1
  · exact row_16_0
  · exact row_16_1
  · exact row_80_0
  · exact row_80_1
  · exact row_48_0
  · exact row_48_1
  · exact row_112_0
  · exact row_112_1
  · exact row_8_0
  · exact row_8_1
  · exact row_72_0
  · exact row_72_1
  · exact row_40_0
  · exact row_40_1
  · exact row_104_0
  · exact row_104_1
  · exact row_24_0
  · exact row_24_1
  · exact row_88_0
  · exact row_88_1
  · exact row_56_0
  · exact row_56_1
  · exact row_120_0
  · exact row_120_1
  · exact row_4_0
  · exact row_4_1
  · exact row_68_0
  · exact row_68_1
  · exact row_36_0
  · exact row_36_1
  · exact row_100_0
  · exact row_100_1
  · exact row_20_0
  · exact row_20_1
  · exact row_84_0
  · exact row_84_1
  · exact row_52_0
  · exact row_52_1
  · exact row_116_0
  · exact row_116_1
  · exact row_12_0
  · exact row_12_1
  · exact row_76_0
  · exact row_76_1
  · exact row_44_0
  · exact row_44_1
  · exact row_108_0
  · exact row_108_1
  · exact row_28_0
  · exact row_28_1
  · exact row_92_0
  · exact row_92_1
  · exact row_60_0
  · exact row_60_1
  · exact row_124_0
  · exact row_124_1
  · exact row_2_0
  · exact row_2_1
  · exact row_66_0
  · exact row_66_1
  · exact row_34_0
  · exact row_34_1
  · exact row_98_0
  · exact row_98_1
  · exact row_18_0
  · exact row_18_1
  · exact row_82_0
  · exact row_82_1
  · exact row_50_0
  · exact row_50_1
  · exact row_114_0
  · exact row_114_1
  · exact row_10_0
  · exact row_10_1
  · exact row_74_0
  · exact row_74_1
  · exact row_42_0
  · exact row_42_1
  · exact row_106_0
  · exact row_106_1
  · exact row_26_0
  · exact row_26_1
  · exact row_90_0
  · exact row_90_1
  · exact row_58_0
  · exact row_58_1
  · exact row_122_0
  · exact row_122_1
  · exact row_6_0
  · exact row_6_1
  · exact row_70_0
  · exact row_70_1
  · exact row_38_0
  · exact row_38_1
  · exact row_102_0
  · exact row_102_1
  · exact row_22_0
  · exact row_22_1
  · exact row_86_0
  · exact row_86_1
  · exact row_54_0
  · exact row_54_1
  · exact row_118_0
  · exact row_118_1
  · exact row_14_0
  · exact row_14_1
  · exact row_78_0
  · exact row_78_1
  · exact row_46_0
  · exact row_46_1
  · exact row_110_0
  · exact row_110_1
  · exact row_30_0
  · exact row_30_1
  · exact row_94_0
  · exact row_94_1
  · exact row_62_0
  · exact row_62_1
  · exact row_126_0
  · exact row_126_1
  · exact row_1_0
  · exact row_1_1
  · exact row_65_0
  · exact row_65_1
  · exact row_33_0
  · exact row_33_1
  · exact row_97_0
  · exact row_97_1
  · exact row_17_0
  · exact row_17_1
  · exact row_81_0
  · exact row_81_1
  · exact row_49_0
  · exact row_49_1
  · exact row_113_0
  · exact row_113_1
  · exact row_9_0
  · exact row_9_1
  · exact row_73_0
  · exact row_73_1
  · exact row_41_0
  · exact row_41_1
  · exact row_105_0
  · exact row_105_1
  · exact row_25_0
  · exact row_25_1
  · exact row_89_0
  · exact row_89_1
  · exact row_57_0
  · exact row_57_1
  · exact row_121_0
  · exact row_121_1
  · exact row_5_0
  · exact row_5_1
  · exact row_69_0
  · exact row_69_1
  · exact row_37_0
  · exact row_37_1
  · exact row_101_0
  · exact row_101_1
  · exact row_21_0
  · exact row_21_1
  · exact row_85_0
  · exact row_85_1
  · exact row_53_0
  · exact row_53_1
  · exact row_117_0
  · exact row_117_1
  · exact row_13_0
  · exact row_13_1
  · exact row_77_0
  · exact row_77_1
  · exact row_45_0
  · exact row_45_1
  · exact row_109_0
  · exact row_109_1
  · exact row_29_0
  · exact row_29_1
  · exact row_93_0
  · exact row_93_1
  · exact row_61_0
  · exact row_61_1
  · exact row_125_0
  · exact row_125_1
  · exact row_3_0
  · exact row_3_1
  · exact row_67_0
  · exact row_67_1
  · exact row_35_0
  · exact row_35_1
  · exact row_99_0
  · exact row_99_1
  · exact row_19_0
  · exact row_19_1
  · exact row_83_0
  · exact row_83_1
  · exact row_51_0
  · exact row_51_1
  · exact row_115_0
  · exact row_115_1
  · exact row_11_0
  · exact row_11_1
  · exact row_75_0
  · exact row_75_1
  · exact row_43_0
  · exact row_43_1
  · exact row_107_0
  · exact row_107_1
  · exact row_27_0
  · exact row_27_1
  · exact row_91_0
  · exact row_91_1
  · exact row_59_0
  · exact row_59_1
  · exact row_123_0
  · exact row_123_1
  · exact row_7_0
  · exact row_7_1
  · exact row_71_0
  · exact row_71_1
  · exact row_39_0
  · exact row_39_1
  · exact row_103_0
  · exact row_103_1
  · exact row_23_0
  · exact row_23_1
  · exact row_87_0
  · exact row_87_1
  · exact row_55_0
  · exact row_55_1
  · exact row_119_0
  · exact row_119_1
  · exact row_15_0
  · exact row_15_1
  · exact row_79_0
  · exact row_79_1
  · exact row_47_0
  · exact row_47_1
  · exact row_111_0
  · exact row_111_1
  · exact row_31_0
  · exact row_31_1
  · exact row_95_0
  · exact row_95_1
  · exact row_63_0
  · exact row_63_1
  · exact row_127_0
  · exact row_127_1

end WangEight.Odd
