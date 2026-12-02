import WangEight.EvenRigid

namespace WangEight.Even

theorem fixed_zero (b : Fin 3) (h : ℤ) (xs : List ℤ) (hlen : xs.length=7)
    (hz : signedDeficit b h xs 6=0) (j : ℕ) : signedDeficit b h xs j=0 := by
  obtain ⟨x,rfl,rfl⟩ := top_zero_rigidity b h xs hlen hz
  apply List.sum_eq_zero
  intro d hd
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hd
  have sub := (List.mem_sublistsLen.mp hy).1
  have e := List.eq_replicate_of_mem (a:=x) (l:=ys)
    (fun a ha => List.eq_of_mem_replicate (sub.subset ha))
  exact e ▸ constant_deficit b ys.length x

theorem freeSigns_even_peak (b : Fin 3) (s : ℕ) (z : ℤ) (hs : s≤6)
    (he : s%2=0) (hz : z%2=0) : freeSigns b s z ≤ freeSigns b s 0 := by
  have hb := b.isLt
  by_cases hr : -10 ≤ z ∧ z ≤ 10
  · obtain ⟨hl,hu⟩ := hr
    interval_cases s <;> first | omega | (interval_cases z <;> first | omega | (fin_cases b <;> decide))
  · rw [freeSigns_vanish b s z (by omega)]
    omega

def ceiling (b : Fin 3) : ℕ → ℕ → ℕ → ℕ
  | 0, s, used => if s%2=0 ∧ used≤6 then freeSigns b s 0 else 0
  | n+1, s, used => ceiling b n (s+1) (used+1) + ceiling b n s (used+2)

theorem countPatterns_le (b : Fin 3) (xs : List ℤ) (s used : ℕ) (p z : ℤ)
    (hs : s≤used) (hz : z%2=0) :
    countPatterns b xs s used p z ≤ ceiling b xs.length s used := by
  induction xs generalizing s used p z with
  | nil =>
    simp only [List.length_nil, ceiling, countPatterns]
    split
    · exact freeSigns_even_peak b s z (by omega) (by omega) hz
    · exact le_rfl
  | cons x xs ih =>
    simp only [List.length_cons, ceiling, countPatterns]
    apply Nat.add_le_add
    · apply ih <;> try omega
      rw [show p*(2*x) = 2*(p*x) by ring]; omega
    · apply ih <;> try omega
      rw [show 2*p*orient x = 2*(p*orient x) by ring]; omega

theorem supportHits_le (b : Fin 3) (h : ℤ) (xs : List ℤ) (hlen : xs.length<6) :
    supportHits b h xs ≤ ceiling b xs.length 0 0 := by
  rw [supportHits, if_neg (by omega)]
  simpa only [List.length_map] using
    countPatterns_le b (xs.map (fun x => orient (xs.headD 0)*(x-xs.headD 0))) 0 0 (-1)
      (-2*orient (xs.headD 0)*h) (by omega)
      (by rw [show -2*orient (xs.headD 0)*h = 2*(-orient (xs.headD 0)*h) by ring]; omega)

def lossCap (b : Fin 3) (j : ℕ) : ℤ :=
  (ceiling b j 0 0 : ℤ) - supportHits b 0 (List.replicate j 0)

theorem signed_lower_bound (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ)
    (hj : j<6) : -(xs.length.choose j : ℤ)*lossCap b j ≤ signedDeficit b h xs j := by
  have step : ∀ ys ∈ xs.sublistsLen j, -lossCap b j ≤ supportDeficit b h ys := by
    intro ys hy
    have hl := List.length_of_sublistsLen hy
    have hi := supportHits_le b h ys (by omega)
    rw [supportDeficit, hl, lossCap]
    rw [hl] at hi
    omega
  have := List.sum_le_sum (f:=fun _ : List ℤ => -lossCap b j) (g:=supportDeficit b h) step
  simpa only [signedDeficit, List.map_const', List.sum_replicate, List.length_sublistsLen,
    nsmul_eq_mul, mul_neg, neg_mul] using this

def topGain (b : Fin 3) : ℕ := if b.val=1 then 9 else 5

/-- Sharp smallest positive six-support deficit in each band. -/
theorem top_gain_gap (b : Fin 3) (w : ℤ) (hw : w ≠ 0) :
    freeSigns b 6 (2*w) + topGain b ≤ freeSigns b 6 0 := by
  have hb := b.isLt
  by_cases hr : -5 ≤ w ∧ w ≤ 5
  · obtain ⟨hlo,hhi⟩ := hr
    interval_cases w <;> first | omega | (fin_cases b <;> decide)
  · rw [freeSigns_vanish b 6 (2*w) (by omega)]
    fin_cases b <;> decide

theorem top_gain_signed (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    signedDeficit b h xs 6 = 0 ∨ (topGain b : ℤ) ≤ signedDeficit b h xs 6 := by
  let L := (xs.sublistsLen 6).map (supportDeficit b h)
  have hn : ∀ t ∈ L, 0 ≤ t := by
    intro t ht
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ht
    exact top_deficit_nonneg b h ys (List.length_of_sublistsLen hy)
  by_cases hall : ∀ t ∈ L, t=0
  · exact Or.inl (List.sum_eq_zero hall)
  · push Not at hall
    obtain ⟨t, ht, ne⟩ := hall
    have hs := List.single_le_sum hn t ht
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ht
    have hl := List.length_of_sublistsLen hy
    have hw : alternating ys - h ≠ 0 := by
      intro e
      exact ne ((top_deficit_zero_iff b h ys hl).2 (by omega))
    have delta := top_gain_gap b _ hw
    apply Or.inr
    change (topGain b : ℤ) ≤ L.sum
    apply le_trans _ hs
    simp only [supportDeficit, supportHits, List.length_replicate, hl, if_true, alternating_zeroes,
      sub_zero, mul_zero]
    omega

end WangEight.Even
