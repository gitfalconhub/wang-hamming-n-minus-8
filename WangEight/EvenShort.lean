import WangEight.EvenRows0
import WangEight.EvenRows1
import WangEight.EvenRows2
import WangEight.EvenShortCore

namespace WangEight.Even

private theorem certAll : (b : Fin 3) → (sparseRows b 7 (shortBudget b)).all (checkRow b) = true
  | ⟨0,_⟩ => short_reflection_0
  | ⟨1,_⟩ => short_reflection_1
  | ⟨2,_⟩ => short_reflection_2

theorem short_local (b : Fin 3) (h : ℤ) (xs : List ℤ) (hx : xs.length=7)
    (m : ℕ) (hm : shortBase b ≤ m) : 0 ≤ localMargin b h xs m := by
  exact short_local_of_check b (certAll b) h xs hx m hm

theorem short_supports (b : Fin 3) (h : ℤ) (xs : List ℤ) (hm : shortBase b ≤ xs.length) :
    (xs.sublists.map (supportHits b h)).sum ≤
      ((List.replicate xs.length (0:ℤ)).sublists.map (supportHits b 0)).sum := by
  have hx : 7≤xs.length := by
    unfold shortBase at hm; split at hm <;> first | omega | (split at hm <;> omega)
  have glo := global_of_local b h (Finset.univ : Finset (Fin xs.length)) xs.get (by simpa using hx)
    (fun T ht => short_local b h _ (by simp [(Finset.mem_powersetCard.mp ht).2]) _ (by simpa using hm))
  rw [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_get] at glo
  have all := main_sum_nonneg b h xs glo hx
  rw [←reference_total]
  have sums (l : List (List ℤ)) : (l.map (supportDeficit b h)).sum =
      ((l.map (fun ys => supportHits b 0 (List.replicate ys.length 0))).sum : ℤ) -
      ((l.map (supportHits b h)).sum : ℤ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,supportDeficit]; ring
  rw [sums] at all
  exact_mod_cast sub_nonneg.mp all

end WangEight.Even
