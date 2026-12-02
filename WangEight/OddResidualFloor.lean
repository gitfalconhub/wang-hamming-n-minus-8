import WangEight.OddResidualScan
import WangEight.OddMidBits

namespace WangEight.Odd
open WangEight.Physical (Limits)

def remainingResidue (b : Fin 3) (m : ℕ) (r : Shape) (e : ℤ) : Bool :=
  let s := setup b m (parities r) e
  let choices := (shapeList r).map (fun u => (offsetBox m).filter (fun v => v%4=u))
  budgetScan (charge b) choices (lossBudget m s) (onShape (fixedRow b m s e))

theorem four_of_either (b : Fin 3) (m : ℕ) (r : Shape) (e : ℤ)
    (test : Middle.fixedPasses b m r e=true ∨ remainingResidue b m r e=true) :
    fourSector b m r e=true := by
  unfold fourSector
  split
  · rfl
  · exact test.resolve_left (by assumption)

def fixedDigitsChecks (b : Fin 3) (m : ℕ) : Prop := ∀ p : Fin 128, ∀ e : Fin 2, ∀ i : Fin 128,
  fourSector b m (Middle.combined (Middle.binaryDigits p) (Middle.binaryDigits i)) (e.val:ℤ) = true

theorem physical_of_digits (b : Fin 3) {m h x} (hm : 7≤m) (lim : Limits m h x)
    (cap : capChecks b) (checks : fixedDigitsChecks b m) :
    0≤localMargin b h (shapeList x) m := by
  let w:=omitOffsets x h
  let p:=parities w
  let t : Shape:=fun i=>(w i/2)%2
  obtain ⟨a,c,d,f,g,j,k,hp⟩:=bits7_surjective p (by intro i; dsimp [p,parities]; omega)
  obtain ⟨a',c',d',f',g',j',k',ht⟩:=bits7_surjective t (by intro i; dsimp [t]; omega)
  let e : Fin 2:=⟨(x 0%2).toNat,by omega⟩
  have hz : (e.val:ℤ)=x 0%2 := by dsimp [e]; omega
  have hres : modShape w=Middle.combined p t := by
    funext i; dsimp [modShape,Middle.combined,p,parities,t]; omega
  have result := checks ⟨_,Middle.codeBits_lt a c d f g j k⟩ e ⟨_,Middle.codeBits_lt a' c' d' f' g' j' k'⟩
  apply fourSector_sound _ hm lim cap
  simpa only [Middle.digits_bits,hp,ht,hz,←hres] using result

end WangEight.Odd
