import WangEight.EvenLarge
import WangEight.Incidence
import Mathlib.Data.Finset.Sort

namespace WangEight.Even

theorem sublistsLen_map_eq {α β : Type*} (l : List α) (f : α → β) (j : ℕ) :
    (l.map f).sublistsLen j = (l.sublistsLen j).map (List.map f) := by
  induction l generalizing j with
  | nil => cases j <;> simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp [List.sublistsLen_succ_cons, ih, List.map_map, Function.comp_def]

theorem sorted_subsets_sum {α : Type*} [LinearOrder α] (S : Finset α) (j : ℕ)
    (f : List α → ℤ) :
    (((S.sort (·≤·)).sublistsLen j).map f).sum =
      ∑ T ∈ S.powersetCard j, f (T.sort (·≤·)) := by
  classical
  let L := (S.sort (·≤·)).sublistsLen j
  have sorted (ys : List α) (hy : ys∈L) : ys.toFinset.sort (·≤·) = ys := by
    have sub := (List.mem_sublistsLen.mp hy).1
    exact (List.toFinset_sort _ (List.Nodup.sublist sub (S.sort_nodup _))).2
      (List.Pairwise.sublist sub (S.pairwise_sort _))
  rw [←List.sum_toFinset f (List.nodup_sublistsLen j (S.sort_nodup _))]
  apply Finset.sum_bij (fun ys _ => ys.toFinset)
  · intro ys hy
    have hys : ys ∈ L := List.mem_toFinset.mp hy
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hys
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro a ha
      simpa using sub.subset (List.mem_toFinset.mp ha)
    · exact (List.toFinset_card_of_nodup (List.Nodup.sublist sub (S.sort_nodup _))).trans len
  · intro y hy z hz eq
    rw [←sorted y (List.mem_toFinset.mp hy), ←sorted z (List.mem_toFinset.mp hz),eq]
  · intro T hT
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hT
    let ys := (S.sort (·≤·)).filter (·∈T)
    have hys : ys.toFinset = T := by
      ext a
      simp only [ys,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
      exact ⟨fun ha => ha.2, fun ha => ⟨sub ha,ha⟩⟩
    refine ⟨ys, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩), hys⟩
    rw [←List.toFinset_card_of_nodup (List.Nodup.filter _ (S.sort_nodup _)), hys, card]
  · intro y hy
    rw [sorted y (List.mem_toFinset.mp hy)]

theorem signed_sorted_sum {α : Type*} [LinearOrder α] (b : Fin 3) (h : ℤ)
    (S : Finset α) (x : α → ℤ) (j : ℕ) :
    signedDeficit b h ((S.sort (·≤·)).map x) j =
      ∑ T ∈ S.powersetCard j, supportDeficit b h ((T.sort (·≤·)).map x) := by
  simpa only [signedDeficit,sublistsLen_map_eq,List.map_map,Function.comp_def] using
    sorted_subsets_sum S j (fun t => supportDeficit b h (t.map x))

/-- Seven-group local conclusions imply the signed global comparison across
the six nonempty support sizes. A center can have repeated height coordinates. -/
theorem global_of_local {α : Type*} [LinearOrder α] (b : Fin 3) (h : ℤ)
    (S : Finset α) (x : α → ℤ) (hs : 7≤S.card)
    (hloc : ∀ T ∈ S.powersetCard 7, 0 ≤ localMargin b h ((T.sort (·≤·)).map x) S.card) :
    0 ≤ ∑ j ∈ Finset.Icc 1 6, signedDeficit b h ((S.sort (·≤·)).map x) j := by
  simp only [signed_sorted_sum]
  apply WangEight.global_nonneg_of_seven S hs
  intro T hT
  have H := hloc T hT
  rw [localMargin_eq_sum] at H
  simpa only [signed_sorted_sum, weight, WangEight.incidenceWeight] using H

theorem large_global {α : Type*} [LinearOrder α] (b : Fin 3) (h : ℤ)
    (S : Finset α) (x : α → ℤ) (hm : largeBase b ≤ S.card) :
    0 ≤ ∑ j ∈ Finset.Icc 1 6, signedDeficit b h ((S.sort (·≤·)).map x) j := by
  have hs : 7 ≤ S.card := by
    unfold largeBase at hm
    split at hm <;> first | omega | (split at hm <;> omega)
  apply global_of_local b h S x hs
  intro T hT
  apply large_nonneg b h _ _ S.card hm
  simp [((Finset.mem_powersetCard.mp hT).2)]

end WangEight.Even
