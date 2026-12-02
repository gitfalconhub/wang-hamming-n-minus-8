import WangEight.OddMidPackedDefs
import WangEight.OddResidueWalsh

namespace WangEight.Odd.Middle

private theorem sameCheap (b : Fin 3) (low high : Shape) (z : ℤ) (j : ℕ) :
    cachedLower b (decodeH (combined low high)) (decodeX (combined low high) z) j =
      cachedLower b (decodeH low) (decodeX low z) j := by
  have hh : decodeH (combined low high)%2=decodeH low%2 := by
    have h:=decodeH_high low high
    change decodeH (addHigh low high)%2=_; omega
  have hx (i) : decodeX (combined low high) z i%2=decodeX low z i%2 := by
    have h:=decodeX_high low high z i
    change decodeX (addHigh low high) z i%2=_; omega
  unfold cachedLower
  rw [cachedCap_congr _ _ _ _ _ _ hx hh]

/-- Transfer one signed or clipped lane into the abstract all-ranks predicate. -/
theorem passAt_of_digits (clip : Bool) (b : Fin 3) (m start i : ℕ) (p : Shape) (z credit : ℤ)
    (third fourth fifth : ℕ) (hi : i<128) (bin : ∀ k, p k=0 ∨ p k=1)
    (hs : 3≤start) (he : start≤6) (hc : credit=startCredit clip b m p z start)
    (h3 : start≤3 → (third >>> (16*i))%65536 =
      fineSum b (decodeH (combined p (binaryDigits i))) (decodeX (combined p (binaryDigits i)) z) 3)
    (h4 : start≤4 → (fourth >>> (16*i))%65536 =
      fineSum b (decodeH (combined p (binaryDigits i))) (decodeX (combined p (binaryDigits i)) z) 4)
    (h5 : start≤5 → (fifth >>> (16*i))%65536 =
      fineSum b (decodeH (combined p (binaryDigits i))) (decodeX (combined p (binaryDigits i)) z) 5)
    (check : lanePass clip b m start i credit third fourth fifth=true) :
    passAt clip m b (combined p (binaryDigits i)) z = true := by
  apply List.any_eq_true.mpr
  refine ⟨start,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  apply decide_eq_true
  have ok := of_decide_eq_true check
  change 0≤credit+
    (if start≤3 then weight m 3*refinedDigit clip b 3 i third else 0)+
    (if start≤4 then weight m 4*refinedDigit clip b 4 i fourth else 0)+
    (if start≤5 then weight m 5*refinedDigit clip b 5 i fifth else 0)+
    weight m 6*topDigit b i at ok
  rw [hc,topDigit_eq _ _ hi bin] at ok
  interval_cases start <;>
    simp (config := {decide:=true}) only [weightedSum,startCredit,rowLower,refinedDigit,sameCheap,
      h3,h4,h5,if_true,if_false,mul_zero,add_zero] at ok ⊢ <;>
    linarith only [ok]

end WangEight.Odd.Middle
