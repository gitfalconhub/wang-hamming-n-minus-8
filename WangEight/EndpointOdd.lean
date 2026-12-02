import WangEight.EndpointScores
import WangEight.OddHitRec

namespace WangEight.Endpoints

private theorem blur_odd (w s : ℕ) (z : ℤ) :
    blur s (fun v => if |v| ≤ (w : ℤ) then 1 else 0) z = WangEight.Odd.hit w s z := by
  induction s generalizing z with
  | zero => exact (WangEight.Odd.hit_zero_row w z).symm
  | succ s ih => rw [blur, ih, ih, WangEight.Odd.hit_succ]

private theorem odd_stop (w s u : ℕ) (h z : ℤ) (hu : s%2=u%2) :
    scan (accept w) [4*h] u (WangEight.Even.phase s) z =
      if u+s%2 ≤ 6 then
        (if |z + (if s%2=1 then 4*h else 0)| ≤ (w:ℤ) then 1 else 0) else 0 := by
  by_cases he : s%2=0
  · have ue : u%2=0 := by omega
    have un : (u+1)%2=1 := by omega
    by_cases hc : u≤6 <;> simp [scan,accept,WangEight.Even.phase,he,ue,un,hc]
  · have se : s%2=1 := by omega
    have ue : u%2=1 := by omega
    have un : (u+1)%2=0 := by omega
    by_cases hc : u+1≤6 <;> simp [scan,accept,WangEight.Even.phase,se,ue,un,hc]

private theorem grouped_odd (w : ℕ) (h : ℤ) (xs : List ℤ) (s u : ℕ) (z : ℤ)
    (hu : s%2=u%2) :
    grouped (scan (accept w) [4*h]) xs s u (WangEight.Even.phase s) z =
      WangEight.Odd.patternHits w h xs s u (WangEight.Even.phase s) z := by
  induction xs generalizing s u z with
  | nil =>
    simp only [grouped,WangEight.Odd.patternHits]
    rw [show scan (accept w) [4*h] u (WangEight.Even.phase s) =
      (fun v => if u+s%2≤6 then
        (if |v+(if s%2=1 then 4*h else 0)| ≤ (w:ℤ) then 1 else 0) else 0)
      from funext (fun v => odd_stop w s u h v hu)]
    by_cases hc : u+s%2≤6
    · simp only [if_pos hc]
      exact (blur_translate s (fun v => if |v|≤(w:ℤ) then 1 else 0) z _).trans (blur_odd _ _ _)
    · simp [hc,blur_zero]
  | cons x xs ih =>
    have ph : WangEight.Even.phase (s+1) = -WangEight.Even.phase s := by
      unfold WangEight.Even.phase; split <;> split <;> omega
    simp only [grouped,WangEight.Odd.patternHits, ←ph]
    rw [ih _ _ _ (by omega),ih _ _ _ (by omega)]
    rfl

theorem odd_exact (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    exact (scan (accept (2*b.val+1)) [4*h]) xs 0 (-1) (-(2*h+1)) =
      WangEight.Odd.supportHits b h xs := by
  rw [WangEight.Odd.supportHits]
  exact (grouped_eq_blur_exact _ xs 0 0 (-1) (-(2*h+1)) (by decide)).symm.trans
    (grouped_odd (2*b.val+1) h xs 0 0 _ rfl)

theorem odd_scan (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    scan (accept (2*b.val+1)) (endpoints xs ++ [4*h]) 0 (-1) (-(2*h+1)) =
      (xs.sublists.map (WangEight.Odd.supportHits b h)).sum := by
  have eq := scan_pairs_eq_supports (accept (2*b.val+1)) xs [4*h] 0 (-1) (-(2*h+1))
  simpa only [odd_exact] using eq

end WangEight.Endpoints
