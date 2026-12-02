import WangEight.OddMidRows
import WangEight.OddCompleteLarge

namespace WangEight.Odd.Middle

/-- The high digit chooses the other representative of each parity modulo four. -/
def combined (p t : Shape) : Shape := fun i => p i+2*t i

def sectors (b : Fin 3) : Prop :=
  ∀ a c d e f g k : Bool, ∀ A C D E F G K : Bool, ∀ z : Fin 2,
    passes b (combined (bits7 a c d e f g k) (bits7 A C D E F G K)) (z.val:ℤ) = true

theorem local_of_sectors (b : Fin 3) (tests : capChecks b) (table : sectors b)
    (h : ℤ) (x : Shape) (m : ℕ) (hh : 0≤h) (hm : startHigh b≤m) :
    0≤localMargin b h (shapeList x) m := by
  let w:=omitOffsets x h
  by_cases zero : topTotal b w=0
  · exact nonnegZero b h x m (by fin_cases b <;> simp [startHigh] at hm <;> omega) hh zero
  let p : Shape := fun i=> w i%2
  let t : Shape := fun i=>(w i/2)%2
  have eq : modShape w=combined p t := by
    funext i; dsimp [modShape,combined,p,t]; omega
  obtain ⟨a,c,d,e,f,g,k,hp⟩ := bits7_surjective p (by intro i; dsimp [p]; omega)
  obtain ⟨a',c',d',e',f',g',k',ht⟩ := bits7_surjective t (by intro i; dsimp [t]; omega)
  let z : Fin 2 := ⟨(x 0%2).toNat,by omega⟩
  have hz : (z.val:ℤ) = x 0%2 := by dsimp [z]; omega
  apply positive_of_passes b h x m hm tests zero
  change passes b (modShape w) (x 0%2)=true
  rw [eq,←hp,←ht,←hz]
  exact table a c d e f g k a' c' d' e' f' g' k' z

end WangEight.Odd.Middle
