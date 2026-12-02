import WangEight.EvenGlobal
import Mathlib.Data.List.FinRange

namespace WangEight.Even

theorem rawTooMany' (b : Fin 3) (xs : List ℤ) (s used : ℕ) (p z : ℤ)
    (hw : 6 < used+xs.length) : countPatterns b xs s used p z = 0 := by
  induction xs generalizing s used p z with
  | nil => simp [countPatterns, show ¬used≤6 by simpa using hw]
  | cons x xs ih =>
    simp only [List.length_cons] at hw
    rw [countPatterns, ih _ (used+1) _ _ (by omega), ih _ (used+2) _ _ (by omega), Nat.zero_add]

theorem supportDeficit_outside (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (hj : xs.length = 0 ∨ 6<xs.length) : 0 ≤ supportDeficit b h xs := by
  rcases hj with hj|hj
  · have e := List.length_eq_zero_iff.mp hj
    subst xs
    simp [supportDeficit, supportHits,countPatterns,freeSigns,orient]; split <;> omega
  · have hn : xs.length≠6 := by omega
    unfold supportDeficit supportHits
    simp only [List.length_replicate, if_neg hn]
    rw [rawTooMany' b _ 0 0 _ _ (by simp; omega),rawTooMany' b _ 0 0 _ _ (by simp; omega)]
    omega

private theorem sum_flat {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sum_by_size {M : Type*} [AddCommMonoid M] (xs : List ℤ) (f : List ℤ → M) :
    (xs.sublists.map f).sum = ((List.range (xs.length+1)).map
      (fun j => ((xs.sublistsLen j).map f).sum)).sum := by
  have perm := (List.range_bind_sublistsLen_perm xs).trans (List.sublists_perm_sublists' xs).symm
  rw [←(perm.map f).sum_eq]
  simp [List.map_flatMap, sum_flat]

theorem main_sum_nonneg (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (H : 0 ≤ ∑ j ∈ Finset.Icc 1 6, signedDeficit b h xs j) (hx : 7≤xs.length) :
    0 ≤ (xs.sublists.map (supportDeficit b h)).sum := by
  rw [sum_by_size]
  change 0 ≤ ((List.range (xs.length+1)).map (signedDeficit b h xs)).sum
  rw [←List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  have sub : Finset.Icc 1 6 ⊆ Finset.range (xs.length+1) := by
    intro j hj
    obtain ⟨_,h₁⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  apply H.trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
  intro j _ hj
  apply List.sum_nonneg
  intro v hv
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hv
  apply supportDeficit_outside
  rw [List.length_of_sublistsLen hy]
  simp only [Finset.mem_Icc,not_and] at hj
  omega

theorem reference_total (b : Fin 3) (xs : List ℤ) :
    (xs.sublists.map (fun ys => supportHits b 0 (List.replicate ys.length 0))).sum =
    ((List.replicate xs.length (0:ℤ)).sublists.map (supportHits b 0)).sum := by
  rw [sum_by_size, sum_by_size, List.length_replicate]
  congr 1
  apply List.map_congr_left
  intro j _
  trans (xs.length.choose j) • supportHits b 0 (List.replicate j 0)
  · have H : ((xs.sublistsLen j).map
        (fun ys => supportHits b 0 (List.replicate ys.length 0))) =
        (xs.sublistsLen j).map (fun _ => supportHits b 0 (List.replicate j 0)) :=
      List.map_congr_left (fun _ hy => by rw [List.length_of_sublistsLen hy])
    rw [H,List.map_const',List.sum_replicate,List.length_sublistsLen]
  · symm
    let ys := List.replicate xs.length (0:ℤ)
    have H : (ys.sublistsLen j).map (supportHits b 0) =
        (ys.sublistsLen j).map (fun _ => supportHits b 0 (List.replicate j 0)) := by
      apply List.map_congr_left
      intro zs hz
      obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hz
      rw [List.eq_replicate_iff.mpr ⟨len, fun a ha => List.eq_of_mem_replicate (sub.subset ha)⟩]
    change ((ys.sublistsLen j).map (supportHits b 0)).sum = _
    rw [H,List.map_const',List.sum_replicate,List.length_sublistsLen]
    simp [ys]

private theorem sums_sub {α : Type*} (xs : List α) (f g : α → ℕ) :
    (xs.map (fun z => (f z : ℤ)-(g z : ℤ))).sum = ((xs.map f).sum : ℤ)-((xs.map g).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem all_supports_le (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (hm : largeBase b ≤ xs.length) :
    (xs.sublists.map (supportHits b h)).sum ≤
      ((List.replicate xs.length (0:ℤ)).sublists.map (supportHits b 0)).sum := by
  have hx : 7≤xs.length := by
    unfold largeBase at hm
    split at hm <;> first | omega | (split at hm <;> omega)
  have h := large_global b h (Finset.univ : Finset (Fin xs.length)) xs.get (by simpa using hm)
  rw [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_get] at h
  have all := main_sum_nonneg b _ xs h hx
  rw [←reference_total]
  unfold supportDeficit at all
  rw [sums_sub] at all
  exact_mod_cast sub_nonneg.mp all

end WangEight.Even
