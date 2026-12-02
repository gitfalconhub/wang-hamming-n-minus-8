import WangEight.Words

/-! Trivial radii and the reduction to exactly three middle bands in each
length parity. -/

namespace WangEight.Words
open Finset

/-- Each change has a non-one endpoint, and each such endpoint can occur in
at most two adjacent pairs. -/
theorem jumps_le_twice_dist_ones {n} (x : Word n) :
    jumps x ≤ 2 * hammingDist x (ones n) := by
  cases n with
  | zero => simp [jumps]
  | succ m =>
    let a : Fin (m+1) → ℕ := fun t => if x t ≠ 1 then 1 else 0
    have hedge (i : Fin m) :
        (if x i.castSucc ≠ x i.succ then 1 else 0) ≤ a i.castSucc + a i.succ := by
      by_cases h : x i.castSucc = 1 <;> by_cases h' : x i.succ = 1 <;> simp [a,h,h'] <;> split <;> omega
    have hj : jumps x = ∑ i : Fin m, if x i.castSucc ≠ x i.succ then 1 else 0 := by
      simp only [jumps, Finset.sum_boole, Nat.cast_id]
    have hw : hammingDist x (ones (m+1)) = ∑ i, a i := by
      simp only [hammingDist, ones, a, Finset.sum_boole, Nat.cast_id]
      congr 1
    have left := Fin.sum_univ_castSucc a
    have right := Fin.sum_univ_succ a
    have both := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hedge i)
    rw [Finset.sum_add_distrib] at both
    rw [hj,hw]
    omega

theorem volume_le_ball {n} (k d : ℕ) (y : Word n) : volume n k d y ≤ ball d y := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩

theorem volume_ones_eq_ball {n k d : ℕ} (hd : 2*d ≤ k) :
    volume n k d (ones n) = ball d (ones n) := by
  unfold volume ball
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  have := jumps_le_twice_dist_ones x
  omega

theorem volume_le_of_twice_radius_le {n k d : ℕ} (hd : 2*d ≤ k) (y : Word n) :
    volume n k d y ≤ volume n k d (ones n) := by
  rw [volume_ones_eq_ball hd, ← ball_eq d y (ones n)]
  exact volume_le_ball k d y

theorem middle_eq_zero_of_half {n d : ℕ} (hn : n = 2*d+1) (y : Word n) : middle d y = 0 := by
  apply card_eq_zero.mpr
  ext x
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  omega

theorem volume_eq_of_half {n d : ℕ} (hn : 8 ≤ n) (hhalf : n = 2*d+1) (y z : Word n) :
    volume n (n-8) d y = volume n (n-8) d z := by
  have hd : 2*d < n := by omega
  apply le_antisymm
  · exact (volume_le_iff_middle_le hn hd y z).mpr (by simp [middle_eq_zero_of_half hhalf])
  · exact (volume_le_iff_middle_le hn hd z y).mpr (by simp [middle_eq_zero_of_half hhalf])

/-- At even length the three central-band inequalities are sufficient at all
admissible radii. A value b = 0, 1, 2 represents correlation width 2b. -/
theorem even_volume_le_of_three {m d : ℕ} (hn : 8 ≤ 2*m) (hd : 2*d < 2*m)
    (y : Word (2*m)) (bands : ∀ b : Fin 3,
      middle (m-1-b.val) (toggle y) ≤ middle (m-1-b.val) (alternating (2*m))) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  by_cases small : 2*d ≤ 2*m-8
  · exact volume_le_of_twice_radius_le small y
  let b : Fin 3 := ⟨m-1-d, by omega⟩
  have hb : m-1-b.val = d := by dsimp [b]; omega
  apply (volume_le_iff_middle_le hn hd _ _).mpr
  simpa only [hb, alternating] using bands b

/-- At odd length the top radius ties, and the next three central bands have
correlation widths 1, 3, and 5. -/
theorem odd_volume_le_of_three {m d : ℕ} (hn : 8 ≤ 2*m+1) (hd : 2*d < 2*m+1)
    (y : Word (2*m+1)) (bands : ∀ b : Fin 3,
      middle (m-1-b.val) (toggle y) ≤ middle (m-1-b.val) (alternating (2*m+1))) :
    volume (2*m+1) (2*m+1-8) d y ≤ volume (2*m+1) (2*m+1-8) d (ones (2*m+1)) := by
  by_cases top : m = d
  · exact (volume_eq_of_half hn (by omega) y _).le
  by_cases small : 2*d ≤ 2*m+1-8
  · exact volume_le_of_twice_radius_le small y
  let b : Fin 3 := ⟨m-1-d, by omega⟩
  have hb : m-1-b.val = d := by dsimp [b]; omega
  apply (volume_le_iff_middle_le hn hd _ _).mpr
  simpa only [hb, alternating] using bands b

end WangEight.Words
