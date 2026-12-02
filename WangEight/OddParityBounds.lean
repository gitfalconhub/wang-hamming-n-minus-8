import WangEight.OddCacheCore
import WangEight.OddRegroup

namespace WangEight.Odd

/-- A closed table check, needed only for the selected band. -/
def capChecks (b : Fin 3) : Prop := ∀ j, 1≤j → j≤5 → blobCheck b j

theorem cached_eq_caps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5)
    (tests : capChecks b) : cachedCap b h x j = caps b h x j :=
  (cached_spec_of_blob b h x j hj hj' (tests j hj hj')).1

theorem cache_le_ref_add (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5)
    (tests : capChecks b) : cachedCap b h x j ≤ (7:ℕ).choose j * fastRef b.val j + extraCap b j :=
  (cached_spec_of_blob b h x j hj hj' (tests j hj hj')).2

def cachedLower (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℤ :=
  ((7:ℕ).choose j * fastRef b.val j : ℕ)-(cachedCap b h x j : ℤ)

theorem cachedLower_le (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5)
    (tests : capChecks b) : cachedLower b h x j ≤ signedDeficit b h (shapeList x) j := by
  rw [signed_eq_ref_sub_mass _ _ _ _ (by omega),cachedLower,
    Regroup.mass_grouped _ _ _ _ hj hj',cached_eq_caps b h x j hj hj' tests]
  have hle := groupValues_le_caps b h x j hj'
  omega

theorem extra_lower (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5)
    (tests : capChecks b) : -(extraCap b j : ℤ) ≤ signedDeficit b h (shapeList x) j := by
  apply le_trans _ (cachedLower_le b h x j hj hj' tests)
  unfold cachedLower
  have hle := cache_le_ref_add b h x j hj hj' tests
  omega

end WangEight.Odd
