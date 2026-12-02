import WangEight.OddGainRows
import WangEight.OddScanMargin

namespace WangEight.Odd

def baseCredit (m : ℕ) (lo : ℕ → ℤ) : ℤ :=
  weight m 1*lo 1+weight m 2*lo 2+weight m 3*lo 3+weight m 4*lo 4+weight m 5*lo 5

structure Stage where
  credit : ℤ
  fourth : List Entry
  fifth : List Entry

def setup (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ) : Stage :=
  let h := decodeH p
  let x := decodeX p e
  ⟨baseCredit m (fun j => ((7:ℕ).choose j * fastRef b.val j : ℕ)-(cachedCap b h x j : ℤ)), prepareGain b 4 h x, prepareGain b 5 h x⟩

def fastTop (b : Fin 3) (w : Shape) : ℕ := ((shapeList w).map (charge b)).sum

theorem fastTop_eq (b : Fin 3) (w : Shape) : fastTop b w = topTotal b w := charge_shape b w

def fixedRow (b : Fin 3) (m : ℕ) (s : Stage) (e : ℤ) (w : Shape) : Bool :=
  let h := decodeH w
  if h<0 then true else
  let loss := fastTop b w
  if loss=0 then true else
  let budget := s.credit+weight m 6 * loss
  let x := decodeX w e
  if accumulateUntil (entryGain b 5 h x) (weight m 5) s.fifth budget then true else
    let afterFive := budget + weight m 5 * rankGain b 5 s.fifth h x
    if accumulateUntil (entryGain b 4 h x) (weight m 4) s.fourth afterFive then true else
      exactShiftRow b m w e

def lossBudget (m : ℕ) (s : Stage) : ℕ := ((-s.credit-1)/weight m 6).toNat

def sector (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ) : Bool :=
  let s := setup b m p e
  budgetScan (charge b) (choicesFor (offsetBox m) p) (lossBudget m s)
    (onShape (fixedRow b m s e))

end WangEight.Odd
