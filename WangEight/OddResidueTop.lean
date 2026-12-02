import WangEight.OddResidue
import WangEight.OddZero

namespace WangEight.Odd

def modShape (w : Shape) : Shape := fun i=> w i%4

def minimumCharge (b : Fin 3) (v : ℤ) : ℕ := if 2≤v%4 then positiveCost b else 0

def residueCost (b : Fin 3) (w : Shape) : ℕ := ((shapeList w).map (minimumCharge b)).sum

def residuePeak (b : Fin 3) : ℕ := if b=0 then 34 else if b=1 then 49 else 41

def positiveMinimum (b : Fin 3) (w : Shape) : ℕ :=
  let t := residueCost b w
  if t=0 then residuePeak b else t

private theorem digit_lower (b : Fin 3) (v : ℤ) : minimumCharge b v ≤ costAt b (level v) := by
  unfold minimumCharge
  split
  · rename_i he
    exact (costAt_gap b _).resolve_left (fun hz=>by rcases (cost_zero_iff b v).mp hz with rfl | rfl <;> omega)
  · omega

private theorem nonbinary_in_small_residue (b : Fin 3) (v : ℤ) (h12 : v%4≤1)
    (hne : v≠0 ∧ v≠1) : residuePeak b ≤ costAt b (level v) := by
  have hl : 3≤level v := by unfold level; split <;> omega
  by_cases hfar : 6≤level v
  · rw [costAt_ge_six b _ hfar]
    fin_cases b <;> decide
  · generalize he : level v = l at hl hfar
    interval_cases l <;> fin_cases b <;> decide

theorem residueCost_eq_sum (b : Fin 3) (w : Shape) :
    residueCost b (modShape w) = ∑ i : Fin 7, minimumCharge b (w i) := by
  simp [residueCost,modShape,shapeList,Fin.sum_univ_succ,minimumCharge]

theorem positiveMinimum_le (b : Fin 3) (w : Shape) (hp : topTotal b w ≠ 0) :
    positiveMinimum b (modShape w) ≤ topTotal b w := by
  have low : residueCost b (modShape w) ≤ topTotal b w := by
    rw [residueCost_eq_sum,topTotal]
    exact Finset.sum_le_sum (fun j _=>digit_lower b (w j))
  dsimp only [positiveMinimum]
  split
  · rename_i hz
    by_contra! bad
    apply hp
    apply (topTotal_zero_iff b w).mpr
    intro i
    by_contra! hn
    have each : minimumCharge b (w i) ≤ residueCost b (modShape w) := by
      rw [residueCost_eq_sum]
      exact Finset.single_le_sum (f:=fun j : Fin 7=>minimumCharge b (w j)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    have hres : w i%4≤1 := by
      unfold minimumCharge at each
      have pp : 0 < positiveCost b := by fin_cases b <;> decide
      split at each <;> omega
    have hi : costAt b (level (w i)) ≤ topTotal b w :=
      Finset.single_le_sum (f:=fun j : Fin 7=>costAt b (level (w j))) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (not_lt_of_ge ((nonbinary_in_small_residue b _ hres hn).trans hi)) bad
  · exact low

end WangEight.Odd
