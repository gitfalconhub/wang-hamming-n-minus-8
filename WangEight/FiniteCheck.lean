import WangEight.FiniteCube
import WangEight.FiniteDigits

namespace WangEight.FiniteCube
open WangEight.Words Finset

def base (n : ℕ) := 2^n + 2

theorem count_eq {n k d} (y : Word n) :
    cumulative (base n) d (read (transform (base n) (seed k n)) y) = volume n k d y := by
  let s := (univ : Finset (Word n)).filter (fun x => jumps x ≤ k)
  have eq : read (transform (base n) (seed k n)) y = ∑ x ∈ s, (base n)^hammingDist x y := by
    rw [read_transform]
    simp only [read_seed, ite_mul, one_mul, zero_mul, s, sum_filter]
  have hc : s.card ≤ 2^n := by
    calc
      s.card ≤ (univ : Finset (Word n)).card := card_filter_le _ _
      _ = _ := by simp [Word]
  rw [eq,cumulative_correct _ _ _ _ (by unfold base; omega)]
  unfold volume
  congr 1
  ext
  simp [s]

def checkAll (f : ℕ → Bool) : {n : ℕ} → Cube n → Bool
  | 0, .leaf v => f v
  | _+1, .node l r => checkAll f l && checkAll f r

theorem all_read (f : ℕ → Bool) {n} (t : Cube n) (y : Word n) (h : checkAll f t = true) :
    f (read t y) = true := by
  induction t with
  | leaf => exact h
  | node a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [read]
    split <;> solve_by_elim

def top : {n : ℕ} → Cube n → ℕ
  | 0, .leaf v => v
  | _+1, .node _ r => top r

theorem top_eq {n} (t : Cube n) : top t = read t (ones n) := by
  induction t with
  | leaf => rfl
  | node a b _ ib =>
    simp only [top,read]
    change top b = read b (ones _)
    exact ib

def lengthCheck (n : ℕ) : Bool :=
  let B := base n
  let t := transform B (seed (n-8) n)
  let v := top t
  let radii := List.range ((n+1)/2)
  checkAll (fun w => radii.all fun d => decide (cumulative B d w ≤ cumulative B d v)) t

theorem of_lengthCheck {n d} (checked : lengthCheck n = true) (hd : 2*d < n) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  unfold lengthCheck at checked
  have hc := all_read _ _ y checked
  have h := List.all_eq_true.mp hc d (List.mem_range.mpr (by omega))
  simpa only [decide_eq_true_eq,top_eq,count_eq] using h

end WangEight.FiniteCube
