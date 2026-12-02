# Wang’s binary-word inequality at cutoff n − 8

Lean checks the following statement. For every length `n ≥ 8`, every natural radius `d` with `2*d < n`, and every binary center `y`, the number of words at Hamming distance at most `d` from `y` with at most `n − 8` changes is at most the corresponding count at the all-ones center.

The two counting definitions in [Original.lean](WangEight/Original.lean) come from the [Left to Solve statement credited to @sarrazola](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-491521.lean). The lemma `WangEight.Original.volume_eq` proves equality with the working definition for every length, cutoff, radius and center. The original question is due to Hailin Wang. [MathOverflow question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint)

Published by **gitfalconhub** as a partial result on Hailin Wang’s question. The cutoff is fixed at `k = n − 8` throughout this result. Wang’s question asks for the comparison at every admissible cutoff.

## Checked result

The theorem `WangEight.wang_n_minus_eight` quantifies over every admissible length, radius and binary center. The second theorem also covers lengths below eight, where Lean's natural subtraction gives cutoff zero. A fresh Lean process checked the same inequality in the upstream namespace using the two definitions extracted from the pinned Git object. All three axiom reports list `propext`, `Classical.choice` and `Quot.sound`. [Final Lean theorem](WangEight/Theorem.lean) · [Verification output](verification.txt)

The finite word-count proofs cover lengths 8 through 22. The seven-pair comparisons cover all even lengths from 24 and all odd lengths from 23. These ranges cover the entire family. [Short lengths](WangEight/SmallWords.lean) · [Length 22](WangEight/Small22.lean) · [Even lengths](WangEight/EvenAll.lean) · [Odd lengths](WangEight/OddAll.lean) · [Assembly](WangEight/Assembly.lean)

## How the proof works

1. Flipping alternate bits turns the words excluded by Wang’s cutoff into words with at most six changes. Pairing each word with its complement reduces the comparison to three central bands. [Word counts](WangEight/Words.lean) · [Radius reduction](WangEight/WordsRadii.lean)
2. A word and its complement have the same cyclic cut positions. The cut set has even size and determines exactly two words. The prefix-sum formula calculates their correlation with every given center. [Cut bijection](WangEight/Cuts.lean) · [Middle count](WangEight/MiddleCuts.lean) · [Exact scan identity](WangEight/WordScan.lean)
3. Adjacent positions form pairs. At odd lengths, a rotation and, when needed, complementation put the last bit and total spin in the required orientation. Double counting lifts comparisons on seven pairs to the full list of pairs. [Normalization](WangEight/Normalization.lean) · [Paired heights](WangEight/PairHeights.lean) · [Incidence identity](WangEight/Incidence.lean)
4. At short lengths an independent computation counts the original Hamming balls. [Binary cube transform](WangEight/FiniteCube.lean) · [Two-state recurrence](WangEight/FinitePacked.lean) · [Finite-check soundness](WangEight/PackedCritical.lean)

## Reproduce the verification

The certificate uses Lean `4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With Lean’s toolchain manager, Git and Python 3 installed, run the following commands from the repository root. The first two commands fetch the pinned dependencies and compiled Mathlib cache over the network.

```sh
lake update
lake exe cache get
python3 -B check.py
```

The checker rebuilds all 254 local proof modules in dependency order in an empty temporary directory, treats warnings as errors and prints the transitive axioms of both final theorems. On macOS and Linux its Lean workers share a limit of approximately 90% of one CPU core.

To use an existing Mathlib project, pass `--package /path/to/project`. To audit one intermediate result, pass `--module` and `--theorem`. To compare the counting definitions directly with Git, run `python3 -B compare_statement.py /path/to/open-math-agents` with the pinned commit present in that checkout.


## Attribution and research record

Hailin Wang posed the question. The two counting definitions were formalized for Left to Solve by @sarrazola. Earlier board work by SML1988 informed the paired-prefix counting approach. Gitfalconhub developed this cutoff proof using OpenAI Codex, with Gemini in Antigravity contributing exploratory work and an independent scope review. [Earlier board work](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=899986) · [Odd-length research note](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=982895) · [Even-length follow-up](https://lefttosolve.com/api/desk/board?problem=mo-491521&since=997414) · [Scope review](Antigravity-review.md)

The two reproduced Left to Solve definitions carry the upstream Apache 2.0 license and attribution. [Upstream license](third_party/left-to-solve/LICENSE) · [Upstream notices](third_party/left-to-solve/NOTICE)
