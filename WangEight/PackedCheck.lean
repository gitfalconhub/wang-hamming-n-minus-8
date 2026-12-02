import WangEight.FinitePacked

namespace WangEight.FiniteCube
open WangEight.Words

def explore (B J : ℕ) (test : State → Bool) : ℕ → State → Bool
  | 0, s => test s
  | m+1, s => explore B J test m (prepend B J 0 s) && explore B J test m (prepend B J 1 s)

theorem explore_path (B J : ℕ) (test : State → Bool) (xs : List (Fin 2)) (s : State)
    (good : explore B J test xs.length s = true) :
    test (xs.foldl (fun v b => prepend B J b v) s) = true := by
  induction xs generalizing s with
  | nil => exact good
  | cons b bs ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp good
    have hb : b=0 ∨ b=1 := by fin_cases b <;> decide
    rcases hb with rfl|rfl <;> exact ih _ (by assumption)

theorem state_list (B J : ℕ) {m} (y : Word m) :
    (List.ofFn y).foldr (prepend B J) initial = state B J y := by
  induction m with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,List.foldr_cons,state,ih]; rfl

def radiiCheck (B J k n refval : ℕ) (s : State) : Bool :=
  let z := s.fresh % J^(k+1) % (J-1)
  let ref := refval % J^(k+1) % (J-1)
  (List.range ((n+1)/2)).all fun d => decide (cumulative B d z ≤ cumulative B d ref)

def packedCheck (n : ℕ) : Bool :=
  let B := base n
  let J := B^(n+1)
  explore B J (radiiCheck B J (n-8) n (state B J (ones n)).fresh) n initial

theorem of_packedCheck {n d} (check : packedCheck n = true) (hd : 2*d < n) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  let B := base n
  let J := B^(n+1)
  let test := radiiCheck B J (n-8) n (state B J (ones n)).fresh
  have h := explore_path B J test (List.ofFn y).reverse initial (by simpa [B,J,test,packedCheck] using check)
  rw [List.foldl_reverse, state_list] at h
  have ok := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  change decide (packedBall B J (n-8) d (state B J y).fresh ≤ packedBall B J (n-8) d (state B J (ones n)).fresh) = true at ok
  simpa only [decide_eq_true_eq,B,J,packed_correct] using ok

end WangEight.FiniteCube
