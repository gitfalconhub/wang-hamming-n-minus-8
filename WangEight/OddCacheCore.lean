import WangEight.OddCapCache

namespace WangEight.Odd

theorem cachedCap_congr (b : Fin 3) (h h' : ℤ) (x y : Shape) (j : ℕ)
    (eq : ∀ i, x i%2=y i%2) (eh : h%2=h'%2) :
    cachedCap b h x j = cachedCap b h' y j := by
  simp only [cachedCap,capIndex,shapeList,List.foldr_cons,List.foldr_nil,eq,eh]

theorem cached_spec_of_blob (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j)
    (hj' : j≤5) (test : blobCheck b j) :
    cachedCap b h x j = caps b h x j ∧
    cachedCap b h x j ≤ (7 : ℕ).choose j * fastRef b.val j + extraCap b j := by
  let y : Shape := fun i=>x i%2
  obtain ⟨a,c,d,e,f,g,k,hem⟩ := bits7_surjective y (by intro i; dsimp[y]; omega)
  let u : Fin 2 := ⟨(h%2).toNat,by omega⟩
  have hu : (u.val:ℤ) = h%2 := by dsimp [u]; omega
  have epar (i) : x i%2=y i%2 := by simp [y]
  have t := test a c d e f g k u
  change cachedCap b (u.val:ℤ) (bits7 a c d e f g k) j = quickCaps b (u.val:ℤ) (bits7 a c d e f g k) j ∧ _ at t
  rw [hem,hu,quickCaps_eq b _ _ _ hj hj'] at t
  rwa [cachedCap_congr b h (h%2) x y j epar (by omega),
    caps_congr b h (h%2) x y j epar (by omega)]

theorem signed_eq_ref_sub_mass (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : j≤6) :
    signedDeficit b h (shapeList x) j =
    ((7 : ℕ).choose j * fastRef b.val j : ℕ) - (mass b h x j : ℤ) := by
  have eq : (((shapeList x).sublistsLen j).map
      (fun t => fastPatterns b h t 0 0 (-1) (-(2*h+1)))) =
      (((shapeList x).sublistsLen j).map (supportHits b h)) := by
    apply List.map_congr_left
    intro t ht
    unfold supportHits
    symm
    exact pattern_eq_fast b h t 0 0 _ _ (by have e:=List.length_of_sublistsLen ht; omega)
  rw [signed_eq_fast b _ _ _ hj]
  simp only [fastD,mass,eq]
  rfl

end WangEight.Odd
