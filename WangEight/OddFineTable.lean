import WangEight.OddResidue

/-! Residue-restricted grouped caps, checked against the original binomial count. -/
namespace WangEight.Odd

def fineQuick (b : Fin 3) (j s p : ℕ) (r : ℤ) : ℕ :=
  match b.val,j,s,r with
  | 0,3,0,0 => [35, 20, 10, 12, 18, 20, 15, 0][p]?.getD 0
  | 0,3,0,1 => [0, 15, 20, 18, 12, 10, 20, 35][p]?.getD 0
  | 0,3,0,2 => [0, 15, 20, 18, 12, 10, 20, 35][p]?.getD 0
  | 0,3,0,3 => [35, 20, 10, 12, 18, 20, 15, 0][p]?.getD 0
  | 0,3,1,0 => [30, 20, 16, 18, 16, 20, 30][p]?.getD 0
  | 0,3,1,1 => [15, 15, 14, 12, 14, 15, 15][p]?.getD 0
  | 0,3,2,0 => [5, 7, 9, 11, 13, 15][p]?.getD 0
  | 0,3,2,1 => [15, 13, 11, 9, 7, 5][p]?.getD 0
  | 0,3,2,2 => [15, 12, 9, 6, 4, 5][p]?.getD 0
  | 0,3,2,3 => [5, 4, 6, 9, 12, 15][p]?.getD 0
  | 0,3,3,0 => [6, 6, 6, 6, 6][p]?.getD 0
  | 0,3,3,1 => [4, 4, 4, 4, 4][p]?.getD 0
  | 0,4,2,0 => [10, 12, 19, 21, 18, 10][p]?.getD 0
  | 0,4,2,1 => [10, 18, 21, 19, 12, 10][p]?.getD 0
  | 0,4,2,2 => [30, 22, 15, 9, 18, 30][p]?.getD 0
  | 0,4,2,3 => [30, 18, 9, 15, 22, 30][p]?.getD 0
  | 0,4,3,0 => [16, 16, 16, 16, 16][p]?.getD 0
  | 0,4,3,1 => [24, 19, 14, 19, 24][p]?.getD 0
  | 0,4,4,0 => [10, 10, 10, 10][p]?.getD 0
  | 0,4,4,1 => [10, 10, 10, 10][p]?.getD 0
  | 0,4,4,2 => [5, 5, 5, 5][p]?.getD 0
  | 0,4,4,3 => [5, 5, 5, 5][p]?.getD 0
  | 0,5,4,0 => [15, 20, 25, 30][p]?.getD 0
  | 0,5,4,1 => [30, 25, 20, 15][p]?.getD 0
  | 0,5,4,2 => [30, 21, 12, 15][p]?.getD 0
  | 0,5,4,3 => [15, 12, 21, 30][p]?.getD 0
  | 0,5,5,0 => [20, 20, 20][p]?.getD 0
  | 0,5,5,1 => [15, 15, 15][p]?.getD 0
  | 1,3,0,0 => [35, 20, 25, 30, 30, 25, 20, 35][p]?.getD 0
  | 1,3,0,1 => [35, 20, 25, 30, 30, 25, 20, 35][p]?.getD 0
  | 1,3,0,2 => [35, 35, 30, 22, 22, 30, 35, 35][p]?.getD 0
  | 1,3,0,3 => [35, 35, 30, 22, 22, 30, 35, 35][p]?.getD 0
  | 1,3,1,0 => [30, 25, 23, 24, 23, 25, 30][p]?.getD 0
  | 1,3,1,1 => [30, 30, 28, 24, 28, 30, 30][p]?.getD 0
  | 1,3,2,0 => [15, 16, 17, 18, 19, 20][p]?.getD 0
  | 1,3,2,1 => [20, 19, 18, 17, 16, 15][p]?.getD 0
  | 1,3,2,2 => [20, 17, 14, 11, 12, 15][p]?.getD 0
  | 1,3,2,3 => [15, 12, 11, 14, 17, 20][p]?.getD 0
  | 1,3,3,0 => [8, 8, 8, 8, 8][p]?.getD 0
  | 1,3,3,1 => [7, 7, 7, 7, 7][p]?.getD 0
  | 1,4,2,0 => [30, 22, 30, 34, 34, 30][p]?.getD 0
  | 1,4,2,1 => [30, 34, 34, 30, 22, 30][p]?.getD 0
  | 1,4,2,2 => [40, 36, 30, 22, 28, 40][p]?.getD 0
  | 1,4,2,3 => [40, 28, 22, 30, 36, 40][p]?.getD 0
  | 1,4,3,0 => [28, 28, 28, 28, 28][p]?.getD 0
  | 1,4,3,1 => [32, 28, 24, 28, 32][p]?.getD 0
  | 1,4,4,0 => [15, 15, 15, 15][p]?.getD 0
  | 1,4,4,1 => [15, 15, 15, 15][p]?.getD 0
  | 1,4,4,2 => [11, 11, 11, 11][p]?.getD 0
  | 1,4,4,3 => [11, 11, 11, 11][p]?.getD 0
  | 1,5,4,0 => [33, 37, 41, 45][p]?.getD 0
  | 1,5,4,1 => [45, 41, 37, 33][p]?.getD 0
  | 1,5,4,2 => [45, 35, 25, 33][p]?.getD 0
  | 1,5,4,3 => [33, 25, 35, 45][p]?.getD 0
  | 1,5,5,0 => [30, 30, 30][p]?.getD 0
  | 1,5,5,1 => [26, 26, 26][p]?.getD 0
  | 2,3,0,0 => [35, 35, 30, 31, 34, 35, 35, 35][p]?.getD 0
  | 2,3,0,1 => [35, 35, 35, 34, 31, 30, 35, 35][p]?.getD 0
  | 2,3,0,2 => [35, 35, 35, 34, 31, 30, 35, 35][p]?.getD 0
  | 2,3,0,3 => [35, 35, 30, 31, 34, 35, 35, 35][p]?.getD 0
  | 2,3,1,0 => [30, 30, 30, 30, 30, 30, 30][p]?.getD 0
  | 2,3,1,1 => [30, 30, 29, 27, 29, 30, 30][p]?.getD 0
  | 2,3,2,0 => [20, 20, 20, 20, 20, 20][p]?.getD 0
  | 2,3,2,1 => [20, 20, 20, 20, 20, 20][p]?.getD 0
  | 2,3,2,2 => [20, 19, 18, 17, 17, 20][p]?.getD 0
  | 2,3,2,3 => [20, 17, 17, 18, 19, 20][p]?.getD 0
  | 2,3,3,0 => [8, 8, 8, 8, 8][p]?.getD 0
  | 2,3,3,1 => [8, 8, 8, 8, 8][p]?.getD 0
  | 2,4,2,0 => [40, 34, 37, 39, 40, 40][p]?.getD 0
  | 2,4,2,1 => [40, 40, 39, 37, 34, 40][p]?.getD 0
  | 2,4,2,2 => [40, 40, 37, 31, 36, 40][p]?.getD 0
  | 2,4,2,3 => [40, 36, 31, 37, 40, 40][p]?.getD 0
  | 2,4,3,0 => [32, 32, 32, 32, 32][p]?.getD 0
  | 2,4,3,1 => [32, 31, 30, 31, 32][p]?.getD 0
  | 2,4,4,0 => [16, 16, 16, 16][p]?.getD 0
  | 2,4,4,1 => [16, 16, 16, 16][p]?.getD 0
  | 2,4,4,2 => [15, 15, 15, 15][p]?.getD 0
  | 2,4,4,3 => [15, 15, 15, 15][p]?.getD 0
  | 2,5,4,0 => [45, 46, 47, 48][p]?.getD 0
  | 2,5,4,1 => [48, 47, 46, 45][p]?.getD 0
  | 2,5,4,2 => [48, 43, 38, 45][p]?.getD 0
  | 2,5,4,3 => [45, 38, 43, 48][p]?.getD 0
  | 2,5,5,0 => [32, 32, 32][p]?.getD 0
  | 2,5,5,1 => [31, 31, 31][p]?.getD 0
  | _,_,_,_ => 0

private def Test (b : Fin 3) (j s : Fin 6) (p : Fin 8) (r : Fin 4) : Prop :=
  3≤j.val → s.val+p.val≤7 → (r.val:ℤ)<period s.val →
  fineQuick b j.val s.val p.val (r.val:ℤ)=finerTable b j.val s.val p.val (7-s.val-p.val) (r.val:ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_checked : ∀ b j s p r, Test b j s p r := by unfold Test; decide +kernel

theorem fineQuick_sound (b : Fin 3) (j s p n : ℕ) (r : ℤ) (hj : 3≤j) (hj' : j≤5)
    (hs : s≤5) (ht : s+p+n=7) (hr : 0≤r ∧ r<period s) : fineQuick b j s p r = finerTable b j s p n r := by
  have hper : period s≤4 := by unfold period; split <;> decide
  have v := all_checked b ⟨j,by omega⟩ ⟨s,by omega⟩ ⟨p,by omega⟩ ⟨r.toNat,by omega⟩
  unfold Test at v
  have bound : s+p≤7 := by omega
  simpa only [show 7-s-p=n by omega, show (r.toNat:ℤ)=r by omega] using (v hj bound (by dsimp; omega))

def fineSum (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => fineQuick b j g.singles.length (posCount g x)
    ((halfOffset g.singles.length h (WangEight.Even.alternating (g.singles.map x)))%period g.singles.length))).sum

private theorem geometry : groups.all (fun g =>
    decide (g.singles.length≤5 ∧ g.singles.length+g.doubles.length=7))=true := by decide

theorem fineSum_eq (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 3≤j) (hj' : j≤5) :
    fineSum b h x j = finerCaps b h x j := by
  unfold fineSum finerCaps
  congr 1
  apply List.map_congr_left
  intro g hg
  have geo := of_decide_eq_true (List.all_eq_true.mp geometry g hg)
  let u := fun i => direction (x i)
  have hu (i) : u i=1 ∨ u i= -1 := by dsimp [u,direction]; split <;> simp
  rw [finerEnvelope_table _ _ _ _ hu]
  apply fineQuick_sound _ _ _ _ _ _ hj hj' geo.1
  · have hp := (WangEight.Even.signs_perm _ (WangEight.Even.marked_unit u hu g)).length_eq
    simp only [List.length_map, WangEight.Even.canonical, List.length_append, List.length_replicate] at hp
    unfold posCount
    dsimp only [u] at hp ⊢
    omega
  · have p : 0<period g.singles.length := by unfold period; split <;> decide
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p⟩

end WangEight.Odd
