import WangEight.EvenTableBase

namespace WangEight.Even

/-- Small primitive upper bounds on the contributions of the different
placements of doubles. Every table entry is recomputed below by the kernel. -/
def quickCap (b : Fin 3) (j s p : ℕ) (r : ℤ) : ℕ :=
  match b.val,j,s,r with
  | 0,1,0,0 => [0, 0, 0, 0, 0, 0, 0, 0][p]?.getD 0
  | 0,1,0,1 => [7, 6, 5, 4, 4, 5, 6, 7][p]?.getD 0
  | 0,2,0,0 => [21, 15, 10, 12, 12, 10, 15, 21][p]?.getD 0
  | 0,2,0,1 => [0, 0, 0, 0, 0, 0, 0, 0][p]?.getD 0
  | 0,2,2,0 => [2, 2, 2, 2, 2, 2][p]?.getD 0
  | 0,2,2,1 => [1, 1, 1, 1, 1, 1][p]?.getD 0
  | 0,3,0,0 => [0, 0, 0, 0, 0, 0, 0, 0][p]?.getD 0
  | 0,3,0,1 => [35, 20, 20, 18, 18, 20, 20, 35][p]?.getD 0
  | 0,3,2,0 => [5, 5, 5, 5, 5, 5][p]?.getD 0
  | 0,3,2,1 => [10, 8, 6, 6, 8, 10][p]?.getD 0
  | 0,4,2,0 => [20, 12, 12, 12, 12, 20][p]?.getD 0
  | 0,4,2,1 => [10, 10, 9, 9, 10, 10][p]?.getD 0
  | 0,4,4,0 => [6, 6, 6, 6][p]?.getD 0
  | 0,4,4,1 => [4, 4, 4, 4][p]?.getD 0
  | 0,5,4,0 => [12, 12, 12, 12][p]?.getD 0
  | 0,5,4,1 => [18, 13, 13, 18][p]?.getD 0
  | 1,1,0,0 => [7, 7, 7, 7, 7, 7, 7, 7][p]?.getD 0
  | 1,1,0,1 => [7, 6, 5, 4, 4, 5, 6, 7][p]?.getD 0
  | 1,2,0,0 => [21, 15, 10, 12, 12, 10, 15, 21][p]?.getD 0
  | 1,2,0,1 => [21, 21, 20, 18, 18, 20, 21, 21][p]?.getD 0
  | 1,2,2,0 => [4, 4, 4, 4, 4, 4][p]?.getD 0
  | 1,2,2,1 => [3, 3, 3, 3, 3, 3][p]?.getD 0
  | 1,3,0,0 => [35, 35, 30, 30, 30, 30, 35, 35][p]?.getD 0
  | 1,3,0,1 => [35, 20, 20, 18, 18, 20, 20, 35][p]?.getD 0
  | 1,3,2,0 => [15, 15, 15, 15, 15, 15][p]?.getD 0
  | 1,3,2,1 => [20, 17, 14, 14, 17, 20][p]?.getD 0
  | 1,4,2,0 => [40, 28, 28, 28, 28, 40][p]?.getD 0
  | 1,4,2,1 => [30, 30, 27, 27, 30, 30][p]?.getD 0
  | 1,4,4,0 => [14, 14, 14, 14][p]?.getD 0
  | 1,4,4,1 => [11, 11, 11, 11][p]?.getD 0
  | 1,5,4,0 => [33, 33, 33, 33][p]?.getD 0
  | 1,5,4,1 => [42, 33, 33, 42][p]?.getD 0
  | 2,1,0,0 => [7, 7, 7, 7, 7, 7, 7, 7][p]?.getD 0
  | 2,1,0,1 => [7, 7, 7, 7, 7, 7, 7, 7][p]?.getD 0
  | 2,2,0,0 => [21, 21, 21, 21, 21, 21, 21, 21][p]?.getD 0
  | 2,2,0,1 => [21, 21, 20, 18, 18, 20, 21, 21][p]?.getD 0
  | 2,2,2,0 => [4, 4, 4, 4, 4, 4][p]?.getD 0
  | 2,2,2,1 => [4, 4, 4, 4, 4, 4][p]?.getD 0
  | 2,3,0,0 => [35, 35, 30, 30, 30, 30, 35, 35][p]?.getD 0
  | 2,3,0,1 => [35, 35, 35, 34, 34, 35, 35, 35][p]?.getD 0
  | 2,3,2,0 => [20, 20, 20, 20, 20, 20][p]?.getD 0
  | 2,3,2,1 => [20, 19, 18, 18, 19, 20][p]?.getD 0
  | 2,4,2,0 => [40, 36, 36, 36, 36, 40][p]?.getD 0
  | 2,4,2,1 => [40, 40, 37, 37, 40, 40][p]?.getD 0
  | 2,4,4,0 => [16, 16, 16, 16][p]?.getD 0
  | 2,4,4,1 => [15, 15, 15, 15][p]?.getD 0
  | 2,5,4,0 => [45, 45, 45, 45][p]?.getD 0
  | 2,5,4,1 => [48, 43, 43, 48][p]?.getD 0
  | _,_,_,_ => 0

private def checkTable (b : Fin 3) (j : Fin 6) (k : Fin 3) (p : Fin 8) (r : Fin 2) : Prop :=
  1≤j.val → 2*k.val+p.val≤7 →
    quickCap b j.val (2*k.val) p.val (r.val:ℤ) =
      tableCap b j.val (2*k.val) p.val (7-2*k.val-p.val) (r.val:ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_all : ∀ b j k p r, checkTable b j k p r := by
  unfold checkTable
  decide +kernel

theorem quickCap_sound (b : Fin 3) (j s p n : ℕ) (r : ℤ)
    (hj1 : 1≤j) (hj5 : j≤5) (hs : s=0 ∨ s=2 ∨ s=4)
    (ht : s+p+n=7) (hr : r=0 ∨ r=1) :
    quickCap b j s p r = tableCap b j s p n r := by
  have val := table_all b ⟨j,by omega⟩ ⟨s/2,by omega⟩ ⟨p,by omega⟩ ⟨r.toNat,by omega⟩
  unfold checkTable at val
  have bound : 2*(s/2)+p≤7 := by omega
  simpa only [show 2*(s/2)=s by omega, show 7-s-p=n by omega, show (r.toNat:ℤ)=r by omega] using
    val hj1 bound

end WangEight.Even
