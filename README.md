# TwoPoint in Lean 4

This Lean 4 project proves the six main results of Yi Han's *Repeated singular values of a random symmetric matrix and decoupled singular value estimates*, revision of 26 December 2026. It uses Lean 4.35.0 and Mathlib v4.35.0.

[中文导读](GUIDE.zh-CN.md) · [两条证明路线](ProofRoutes.zh-CN.md) · [Offline proof explorer](ProofGuide.html)

The main question is how often the spectrum of a random symmetric matrix meets two prescribed intervals at once. In the bulk, when the centers are separated by at least $\Delta/\sqrt n$, the bound for radii $t/\sqrt n$ and $u/\sqrt n$ is $Ctu + C e^{-cn}$. A separate argument bounds the probability of any repeated singular value by $C e^{-cn}$ across the full spectrum.

## Main results

The theorem names below are in the `TwoPoint.Paper` namespace. The [model](TwoPoint/Model.lean) specifies the common entry law, including the moment condition (1.1).

| Paper | Result | Lean entry points |
| --- | --- | --- |
| Proposition 1.1 | One location | [`proposition11`, `proposition11_bounded`](TwoPoint/MainTheorems.lean#L12) |
| Theorem 1.2 | Two bulk locations | [`theorem12`](TwoPoint/MainTheorems.lean#L32), [`separated_pair`](TwoPoint/Consequences.lean) |
| Corollary 1.3 | Macroscopic and mesoscopic separation | [`corollary13`](TwoPoint/MainTheorems.lean#L44) |
| Theorem 1.4 | Bounded normalized shifts | [`theorem14`](TwoPoint/MainTheorems.lean#L56) |
| Corollary 1.5 | Gaps and simplicity | [`corollary15`](TwoPoint/MainTheorems.lean#L69), [`direct_gap`, `direct_simple`](TwoPoint/DirectSimplicity.lean#L13) |
| Corollary 1.6 | Affine relations | [`corollary16`](TwoPoint/MainTheorems.lean#L117) |

The [clean build and axiom audit](VERIFICATION.txt) covers 286 modules. The [kernel replay](KERNEL_REPLAY.txt) checked 3,129 distinct project declarations. For a searchable index of the proofs and their dependencies, download [ProofGuide.html](ProofGuide.html) and open it locally in a browser. The source code is embedded in the file.

## Where to start

* [MainTheorems](TwoPoint/MainTheorems.lean) gives the probability inequalities directly as `TwoPoint.Paper.proposition11` through `TwoPoint.Paper.corollary16`. Corollary 1.5 has separate bulk, full-spectrum and simplicity theorems.
* [ArithmeticProof](TwoPoint/ArithmeticProof.lean) proves Theorem 3.1, discharges `ArithmeticInput`, and assembles the complete proof in `TwoPoint.Paper.statements (B : ℝ)`. Its type is [Statements](TwoPoint/Original.lean). The bounds hold uniformly over all [samples](TwoPoint/Model.lean) satisfying (1.1).
* [DirectSimplicity](TwoPoint/DirectSimplicity.lean) proves (1.7) and simplicity via the bounded-window starting estimates. The dependency check in [Audit.lean](Audit.lean) verifies that this proof uses Lemma 2.1 and Theorem 3.1 and bypasses Lemma 4.1, the complex local law and the six-step iteration.
* [LeastShift](TwoPoint/LeastShift.lean) proves the identity between the least singular value after a shift and the distance to the spectrum. [Singular](TwoPoint/Singular.lean) handles multiplicities and the adjacent gap event.
* [Delocalization](TwoPoint/Delocalization.lean) proves Lemma 2.1 from the entry assumptions. [LocalCounts](TwoPoint/LocalCounts.lean) proves Lemma 4.1 via resolvents at two heights. Its statement in the original units is [Paper.lemma41](TwoPoint/FromArithmetic.lean).
* [SpectralBorel](TwoPoint/SpectralBorel.lean) establishes measurability of the spectral events. [Transfer](TwoPoint/Transfer.lean) applies their probabilities to any independent upper triangle with this law. [Bernoulli](TwoPoint/Bernoulli.lean) includes the fair sign example.
* [Intermediate](TwoPoint/Intermediate.lean) gives the statements for §§2, 3, 6 and 8. [LocalSemicircle](TwoPoint/LocalSemicircle.lean) proves (4.2) with arbitrary fixed positive accuracy. [TruncatedMoment](TwoPoint/TruncatedMoment.lean) and [ProductTail](TwoPoint/ProductTail.lean) prove Lemmas 7.1 and 7.2 separately from the main iteration.
* [GapMinimum](TwoPoint/GapMinimum.lean) handles +∞ for an empty minimum and proves the zero-gap equivalence. [Consequences](TwoPoint/Consequences.lean) gives the interval, separated-pair, stretched-exponential and moving-endpoint versions.
* [Section map](STATUS.md) records the proof strategy, intermediate reductions and differences from the paper. The development formalizes proofs of the results. Some intermediate estimates and arguments are replaced by alternatives. It does not transcribe the illustrations, historical comparisons or every intermediate display.
* [Verification log](VERIFICATION.txt) records the clean build, Lean version, declaration audit and source digest.

## Rebuild

From this directory, with Lean and Lake installed through elan, run

```sh
lake exe cache get
python3 verify.py
```

With a prebuilt Mathlib v4.35.0 checkout and its Lake dependencies, run `python3 verify.py --packages /path/to/.lake/packages`. This is the method used for the included log. The package directory should contain mathlib and its dependencies, each with built Lean objects. No third-party binaries are included here.

The verification script compiles each local source in dependency order in a fresh temporary directory, treats warnings as errors, checks root import coverage and runs [Audit.lean](Audit.lean). The audit inspects all local declarations, including compiler-generated declarations, rejecting local axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The log prints the types of the final entry points so the assumptions can be inspected separately. For ordinary development use `lake build` and `lake env lean Audit.lean`.

A separate [kernel replay](KERNEL_REPLAY.txt) rechecks every distinct project declaration against Mathlib. After `lake build`, run `lake env lean --run ReplayCheck.lean`. This optional [driver](ReplayCheck.lean) uses the Lean kernel. A few identical equation lemmas generated in separate modules share a name. The driver compares their types and bodies before deduplicating.

## Mathematical conventions

A sample fixes a positive dimension and a real probability law satisfying (1.1). Coordinates are indexed by ordered pairs. The matrix at (i,j) reads the independent coordinate at (min i j, max i j). The unused lower-triangle coordinates have no effect. The entry law and dimension are universally quantified after both constants in `Bound`.

Internally, eigenvalues, shifts and affine offsets are multiplied by √n. With this convention a radius is δ, the bulk endpoint is (2−κ)n and the gap threshold is ε/n. [Original.lean](TwoPoint/Original.lean) proves the conversions back to the units of §1, including ε times n to the power −3/2. [Singular.lean](TwoPoint/Singular.lean) proves the relation to the ordered singular values with multiplicity. The bounds use Mathlib's `Measure.real`. The headline events are Borel measurable. Upper bounds on auxiliary events may use outer probability so a measurable choice of eigenvectors is unnecessary.

For the precise scope of each claim, inspect its Lean type. For example, open a file in this project with the Lean extension and enter

```lean
import TwoPoint
#check TwoPoint.Paper.statements
#print TwoPoint.Paper.Statements
#check TwoPoint.Paper.theorem12
#check TwoPoint.Paper.corollary15_simple
#check TwoPoint.theorem31
#check TwoPoint.Paper.lemma41
#print axioms TwoPoint.Paper.statements
```
