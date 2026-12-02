import WangEight.RadixPacked
import WangEight.PackedSymmetry
import WangEight.Small22Core

namespace WangEight.FiniteCube

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem shiftB22 (v : ℕ) : v <<< 23 = 0x800000*v := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm]

private theorem shiftJ22 (v : ℕ) : v <<< 529 = (0x800000^23)*v := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm,show (2:ℕ)^529=0x800000^23 by decide +kernel]

def small22State (s : State) : Small22Core.State := ⟨s.afterZero,s.afterOne,s.fresh⟩

private theorem left22 (B J : ℕ) (hB : ∀ v : ℕ, v <<< 23=B*v) (hJ : ∀ v : ℕ, v <<< 529=J*v) (s : State) :
    small22State (prepend B J 0 s) = Small22Core.left (small22State s) := by
  let a := s.afterZero
  let c := s.afterOne
  change Small22Core.State.mk (a+J*(B*c)) (J*a+B*c) (a+B*c) =
    Small22Core.State.mk (a+((c <<< 23) <<< 529)) ((a <<< 529)+(c <<< 23)) (a+(c <<< 23))
  rw [hJ,hJ,hB]

private theorem right22 (B J : ℕ) (hB : ∀ v : ℕ, v <<< 23=B*v) (hJ : ∀ v : ℕ, v <<< 529=J*v) (s : State) :
    small22State (prepend B J 1 s) = Small22Core.right (small22State s) := by
  let a := s.afterZero
  let c := s.afterOne
  change Small22Core.State.mk (B*a+J*c) (J*(B*a)+c) (B*a+c) =
    Small22Core.State.mk ((a <<< 23)+(c <<< 529)) (((a <<< 23) <<< 529)+c) ((a <<< 23)+c)
  rw [hJ,hJ,hB]

set_option maxHeartbeats 2000000 in
private theorem test22 (s : State) : lowTest 22 0x800000 s = Small22Core.okay (small22State s) := by
  simp only [lowTest,critical,List.all_cons,List.all_nil,Bool.and_true]
  rfl

theorem small22_explore (r : ℕ) (s : State) :
    explore 0x800000 (0x800000^23) (lowTest 22 0x800000) r s = Small22Core.explore r (small22State s) := by
  induction r generalizing s with
  | zero => exact test22 s
  | succ r ih => simp only [explore,Small22Core.explore,ih,left22 _ _ shiftB22 shiftJ22, right22 _ _ shiftB22 shiftJ22]

end WangEight.FiniteCube
