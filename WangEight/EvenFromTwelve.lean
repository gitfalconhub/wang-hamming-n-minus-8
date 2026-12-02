import WangEight.EvenShort
import WangEight.EvenReplayProof
import WangEight.PhysicalLocal
import WangEight.EvenCache0
import WangEight.EvenCheck0_12
import WangEight.EvenCheck0_13
import WangEight.EvenCheck0_14
import WangEight.EvenCheck0_15
import WangEight.EvenCheck0_16
import WangEight.EvenCheck0_17
import WangEight.EvenCheck0_18
import WangEight.EvenCheck0_19
import WangEight.EvenCheck0_20
import WangEight.EvenCheck0_21
import WangEight.EvenCheck0_22
import WangEight.EvenCheck0_23
import WangEight.EvenCheck0_24
import WangEight.EvenCheck0_25
import WangEight.EvenCheck0_26
import WangEight.EvenCheck0_27
import WangEight.EvenCheck0_28
import WangEight.EvenCheck0_29
import WangEight.EvenCache1
import WangEight.EvenCheck1_12
import WangEight.EvenCheck1_13
import WangEight.EvenCheck1_14
import WangEight.EvenCheck1_15
import WangEight.EvenCheck1_16
import WangEight.EvenCheck1_17
import WangEight.EvenCheck1_18
import WangEight.EvenCheck1_19
import WangEight.EvenCheck1_20
import WangEight.EvenCheck1_21
import WangEight.EvenCheck1_22
import WangEight.EvenCheck1_23
import WangEight.EvenCheck1_24
import WangEight.EvenCheck1_25
import WangEight.EvenCache2
import WangEight.EvenCheck2_12
import WangEight.EvenCheck2_13
import WangEight.EvenCheck2_14
import WangEight.EvenCheck2_15
import WangEight.EvenCheck2_16
import WangEight.EvenCheck2_17
import WangEight.EvenCheck2_18

namespace WangEight.Even

private theorem exact0 (m : ℕ) (hm1 : 12≤m) (hm2 : m<30) : checkLength 0 m=true := by
  interval_cases m
  · exact checked_0_12
  · exact checked_0_13
  · exact checked_0_14
  · exact checked_0_15
  · exact checked_0_16
  · exact checked_0_17
  · exact checked_0_18
  · exact checked_0_19
  · exact checked_0_20
  · exact checked_0_21
  · exact checked_0_22
  · exact checked_0_23
  · exact checked_0_24
  · exact checked_0_25
  · exact checked_0_26
  · exact checked_0_27
  · exact checked_0_28
  · exact checked_0_29

private theorem exact1 (m : ℕ) (hm1 : 12≤m) (hm2 : m<26) : checkLength 1 m=true := by
  interval_cases m
  · exact checked_1_12
  · exact checked_1_13
  · exact checked_1_14
  · exact checked_1_15
  · exact checked_1_16
  · exact checked_1_17
  · exact checked_1_18
  · exact checked_1_19
  · exact checked_1_20
  · exact checked_1_21
  · exact checked_1_22
  · exact checked_1_23
  · exact checked_1_24
  · exact checked_1_25

private theorem exact2 (m : ℕ) (hm1 : 12≤m) (hm2 : m<19) : checkLength 2 m=true := by
  interval_cases m
  · exact checked_2_12
  · exact checked_2_13
  · exact checked_2_14
  · exact checked_2_15
  · exact checked_2_16
  · exact checked_2_17
  · exact checked_2_18

private theorem certCache (b : Fin 3) (j : ℕ) (hj : 1≤j) (hj5 : j≤5) : cacheTest b j=true := by
  fin_cases b <;> interval_cases j
  · exact cache_0_1
  · exact cache_0_2
  · exact cache_0_3
  · exact cache_0_4
  · exact cache_0_5
  · exact cache_1_1
  · exact cache_1_2
  · exact cache_1_3
  · exact cache_1_4
  · exact cache_1_5
  · exact cache_2_1
  · exact cache_2_2
  · exact cache_2_3
  · exact cache_2_4
  · exact cache_2_5

theorem local_from_twelve (b : Fin 3) (m : ℕ) (hm : 12≤m) (h : ℤ) (x : Shape)
    (box : ∀ i, |offsets x h i|+3≤(m:ℤ)) : 0≤localMargin b h (shapeList x) m := by
  by_cases hl : shortBase b≤m
  · exact short_local b h _ rfl m hl
  · apply verified_length b m _ (certCache b) h x box
    fin_cases b
    · exact exact0 m hm (by change ¬30≤m at hl; omega)
    · exact exact1 m hm (by change ¬26≤m at hl; omega)
    · exact exact2 m hm (by change ¬19≤m at hl; omega)

end WangEight.Even

namespace WangEight
open Words

/-- Every even length ≥24 of Wang's original n−8 binary-word inequality. -/
theorem wang_even_from_twelve {m d : ℕ} (hm : 12≤m) (hd : 2*d<2*m) (y : Word (2*m)) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  apply even_volume_le_of_three (by omega) hd
  intro b
  apply Physical.even_band_of_local (by omega)
  intro h x lim
  exact Even.local_from_twelve b m hm h x lim.offsets

end WangEight
