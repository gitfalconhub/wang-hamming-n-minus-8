import WangEight.PairHeights

namespace WangEight.Prefix
open WangEight.Words WangEight.Cuts WangEight.Endpoints

private theorem ref_step (n : ℕ) :
    spins (alternating (n+1)) = spins (alternating n) ++ [if n%2=0 then 1 else -1] := by
  unfold spins
  rw [List.ofFn_succ',List.concat_eq_append]
  congr 2
  by_cases h : n%2 = 0
  · simp [spin,alternating,toggle,mapBits,ones,h]
  · have hu : n%2=1 := by omega
    simp [spin,alternating,toggle,mapBits,ones,hu]

private theorem ref_even_sums (m : ℕ) :
    (spins (alternating (2*m))).sum = 0 ∧
    heights (spins (alternating (2*m))) 0 = endpoints (List.replicate m 0) := by
  induction m with
  | zero => simp [spins,heights,endpoints]
  | succ m ih =>
    have hstep : spins (alternating (2*(m+1))) = spins (alternating (2*m)) ++ [1,-1] := by
      change spins (alternating (2*m+1+1)) = _
      rw [ref_step, ref_step (2*m)]
      simp [List.append_assoc]
    rw [hstep, List.sum_append, ih.1, heights_append, ih.1, ih.2, List.replicate_succ']
    simp [heights,endpoints,pair,direction]

theorem reference_even (m : ℕ) :
    total (alternating (2*m)) = 0 ∧
    heights (spins (alternating (2*m))) 0 = endpoints (List.replicate m 0) :=
  ⟨(spins_sum _).symm.trans (ref_even_sums m).1,(ref_even_sums m).2⟩

theorem reference_odd (m : ℕ) :
    total (alternating (2*m+1)) = 1 ∧
    heights (spins (alternating (2*m+1))) 0 = endpoints (List.replicate m 0) ++ [0] := by
  rw [←spins_sum, ref_step, List.sum_append, (ref_even_sums m).1,
    heights_append, (ref_even_sums m).1, (ref_even_sums m).2]
  simp [heights]

end WangEight.Prefix
