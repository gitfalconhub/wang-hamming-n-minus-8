import WangEight.EvenReplay

namespace WangEight.Even

/-- Only three leading parity coordinates are fixed, preserving the complete
set of bit patterns while keeping the kernel's transient state bounded. -/
def slice (b : Fin 3) (m : ℕ) (p : List ℤ) : Bool :=
  (bitRows 4).all (fun suf => ([0,1]:List ℤ).all (fun e=>sector b m (p++suf) e))

private theorem splitBits :
    bitRows 7 = (bitRows 3).flatMap (fun p => (bitRows 4).map (p++·)) := by decide

theorem from_slices (b : Fin 3) (m : ℕ)
    (h : ∀ p∈bitRows 3, slice b m p=true) : checkLength b m=true := by
  apply List.all_eq_true.mpr
  intro r hr
  rw [splitBits] at hr
  obtain ⟨p,hp,t⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp t
  exact List.all_eq_true.mp (h p hp) _ hs

end WangEight.Even
