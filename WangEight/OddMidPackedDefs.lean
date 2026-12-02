import WangEight.OddMidBits

/-! A certificate checks one low orientation against all 128 high orientations.
Only the ranks selected by its threshold carry refined tables. -/
namespace WangEight.Odd.Middle

/-- Pack the top floors in seven-bit digits for each band. -/
def floorBlob (b : Fin 3) : ℕ :=
  if b=0 then 0xc552a46a91a338a91a3388ce1c2aa91a3388ce1c2a8ce1c2a70a951ca91a3388ce1c2a8ce1c2a70a951c8ce1c2a70a951c70a951c5470e0ea91a3388ce1c2a8ce1c2a70a951c8ce1c2a70a951c70a951c5470e0e8ce1c2a70a951c70a951c5470e0e70a951c5470e0e5470e0e3838722 else if b=1 then 0xc552a46a91a338a91a3388ce1c2aa91a3388ce1c2a8ce1c2a70a951ca91a3388ce1c2a8ce1c2a70a951c8ce1c2a70a951c70a951c5470e0ea91a3388ce1c2a8ce1c2a70a951c8ce1c2a70a951c70a951c5470e0e8ce1c2a70a951c70a951c5470e0e70a951c5470e0e5470e0e3838731 else 0x549121e4878f184878f183c60c124878f183c60c123c60c12304890c4878f183c60c123c60c12304890c3c60c12304890c304890c24306064878f183c60c123c60c12304890c3c60c12304890c304890c24306063c60c12304890c304890c2430606304890c243060624306061818329

def topDigit (b : Fin 3) (i : ℕ) := (floorBlob b >>> (7*i))%128

set_option maxHeartbeats 0 in
private theorem floorDigits : ∀ b : Fin 3, ∀ i : Fin 128, topDigit b i.val = floorAt b i.val := by decide +kernel

theorem topDigit_eq (b : Fin 3) (p : Shape) {i : ℕ} (hi : i<128) (bin : ∀ k, p k=0 ∨ p k=1) :
    topDigit b i = positiveMinimum b (combined p (binaryDigits i)) :=
  (floorDigits b ⟨i,hi⟩).trans (floorAt_eq _ _ _ bin)

/-- Contribution from the ranks below the chosen refinement threshold. -/
def startCredit (clip : Bool) (b : Fin 3) (m : ℕ) (p : Shape) (z : ℤ) (start : ℕ) : ℤ :=
  let h := decodeH p
  let x := decodeX p z
  weightedSum m (fun j => if j<start then clipped clip (cachedLower b h x j) else 0)

def refinedDigit (clip : Bool) (b : Fin 3) (j i block : ℕ) : ℤ :=
  clipped clip (((7:ℕ).choose j * fastRef b.val j : ℕ)-(((block >>> (16*i))%65536 : ℕ):ℤ))

def lanePass (clip : Bool) (b : Fin 3) (m start i : ℕ) (credit : ℤ) (third fourth fifth : ℕ) : Bool :=
  decide (0 ≤ credit+
    (if start≤3 then weight m 3*refinedDigit clip b 3 i third else 0)+
    (if start≤4 then weight m 4*refinedDigit clip b 4 i fourth else 0)+
    (if start≤5 then weight m 5*refinedDigit clip b 5 i fifth else 0)+
    weight m 6*topDigit b i)

/-- The numeric part contains only integer arithmetic on supplied tables. -/
def allLanes (clip : Bool) (b : Fin 3) (m start : ℕ) (credit : ℤ) (third fourth fifth : ℕ) : Bool :=
  (List.range 128).all fun i => lanePass clip b m start i credit third fourth fifth

structure Candidate where
  start : ℕ
  credit : ℤ
  third : ℕ
  fourth : ℕ
  fifth : ℕ

def valid (b : Fin 3) (p : ℕ) (z : ℤ) (c : Candidate) : Prop :=
  3≤c.start ∧ c.start≤6 ∧ c.credit=startCredit true b (startHigh b) (binaryDigits p) z c.start ∧
    allLanes true b (startHigh b) c.start c.credit c.third c.fourth c.fifth=true

instance validDecidable (b : Fin 3) (p : ℕ) (z : ℤ) (c : Candidate) : Decidable (valid b p z c) := by
  unfold valid
  infer_instance

end WangEight.Odd.Middle
