import WangEight.OddResidualFloor
import WangEight.OddFloorDigits
import WangEight.OddMidPacked

namespace WangEight.Odd.FloorCheck
open Middle

def orientation (b : Fin 3) (m p : ℕ) (e : ℤ) : Prop := ∀ i : Fin 128,
  fourSector b m (combined (binaryDigits p) (binaryDigits i)) e=true

theorem of_tested (b : Fin 3) (m p : ℕ) (z : ℤ) (c : Candidate) (bad : List ℕ)
    (data : tested b m (binaryDigits p) z c bad)
    (h3 : c.start≤3 → c.third=Packed.caps b 3 (binaryDigits p) z)
    (h4 : c.start≤4 → c.fourth=Packed.caps b 4 (binaryDigits p) z)
    (h5 : c.start≤5 → c.fifth=Packed.caps b 5 (binaryDigits p) z) : orientation b m p z := by
  obtain ⟨hs,he,hc,covered,rest⟩:=data
  intro i
  apply four_of_either
  have u := List.all_eq_true.mp covered i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true] at u
  rcases u with pass|mem
  · left
    apply passAt_of_lane false b m c.start i.val (binaryDigits p) z c.credit c.third c.fourth c.fifth
      i.isLt _ hs he hc h3 h4 h5 pass
    intro k; unfold binaryDigits; omega
  · right
    exact List.all_eq_true.mp rest i.val (by simpa using mem)

end WangEight.Odd.FloorCheck
