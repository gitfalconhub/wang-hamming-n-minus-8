# Independent scope review

The Gemini 4 Hydrogen High conversation **Wang Inequality Swarm Analysis** in Antigravity reviewed the coverage of the completed claim. It identified that the direct lengths 8–22 together with the odd lengths from 23 and even lengths from 24 cover every length from eight. For integral radii, the condition `2*d < n` is equivalent to `0 ≤ d ≤ floor((n−1)/2)` when `d` is natural.

Gemini highlighted the sharp boundary at length eight. Cutoff zero admits only the two constant words. Every radius from zero through three contains at most one of them. At radius four, the word `11110000` contains both, while the ball around `11111111` still contains just one. We independently enumerated all 256 centers at the four allowed radii and checked the two counts at radius four.

The Lean kernel supplied the formal verification. Under Lean’s natural subtraction, the accompanying corollary also covers lengths below eight with cutoff zero. [Theorem](WangEight/Theorem.lean) · [Kernel output](verification.txt)
