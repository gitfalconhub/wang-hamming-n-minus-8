import WangEight.PackedSymmetry
import WangEight.Small21Core

namespace WangEight.FiniteCube

def small21State (s : State) : Small21Core.State := ⟨s.afterZero,s.afterOne,s.fresh⟩

private theorem small21_left (s : State) :
    small21State (prepend (base 21) ((base 21)^22) 0 s) = Small21Core.left (small21State s) := rfl

private theorem small21_right (s : State) :
    small21State (prepend (base 21) ((base 21)^22) 1 s) = Small21Core.right (small21State s) := rfl

set_option maxHeartbeats 2000000 in
private theorem small21_test (s : State) : critTest 21 s = Small21Core.okay (small21State s) := by
  -- Each closed bound reduces to the matching all-ones coefficient.
  simp only [critTest,scoreLe,critical,List.all_cons,List.all_nil,Bool.and_true]
  rfl

theorem small21_explore (n : ℕ) (s : State) :
    explore (base 21) ((base 21)^22) (critTest 21) n s = Small21Core.explore n (small21State s) := by
  induction n generalizing s with
  | zero => exact small21_test s
  | succ n ih =>
    simp only [explore,Small21Core.explore,ih,small21_left,small21_right]

end WangEight.FiniteCube
