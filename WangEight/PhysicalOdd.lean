import WangEight.PhysicalLocal
import WangEight.OddTotals

namespace WangEight.Physical
open WangEight.Words

/-- A numerical finite certificate on the necessary physical shape bounds gives
the original odd-length central band without any assumption about other words. -/
theorem odd_band_of_local {m : ℕ} (hm : 7≤m) (b : Fin 3) (y : Word (2*m+1))
    (cert : ∀ h x, Limits m h x → 0≤Odd.localMargin b h (Odd.shapeList x) m) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m+1)) := by
  apply odd_band (by omega)
  intro h xs hh hx w
  rw [←hx]
  apply Odd.supports_of_margins b h xs (by omega)
  intro ys hy
  obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hy
  obtain ⟨x,xe⟩ := exists_shape ys len
  have ws := w.sublist sub
  rw [←xe] at ws ⊢
  simpa only [hx] using cert h x (ws.limits hh)

end WangEight.Physical
