# TwoPoint in Lean 4

This repository proves all seven results in §1 of Yi Han's *Repeated singular values of a random symmetric matrix and decoupled singular value estimates*, **30 December 2026 revision**. The main entry point is [`TwoPoint.Uniform.statements`](TwoPoint/UniformStatements.lean). It takes the moment bound `B` and proves the result for all admissible entry laws and positive dimensions. The code uses Lean 4.35.0 and Mathlib v4.35.0.

[新版中文导读](REVISION.zh-CN.md) · [Proof map and scope](STATUS.md) · [Offline proof explorer](ProofGuide.html) · [Build and audit](VERIFICATION.txt) · [Kernel replay](KERNEL_REPLAY.txt)

## What changed

The new estimates apply to **all real centers**. For closed intervals of radii $t/\sqrt n$ and $u/\sqrt n$, the chance of hitting the intervals with **different eigenvalue labels** is at most $Ctu+Ce^{-cn}$. This includes coincident intervals and repeated eigenvalues. Allowing the same label in both windows adds an overlap term $C\sqrt n\,|I_1\cap I_2|$. The [count identity](TwoPoint/Overlap.lean) isolates that term. The [gap bound](TwoPoint/UniformTheorems.lean) is linear in $\varepsilon$ at scale $\varepsilon n^{-3/2}$, across the entire spectrum.

The six results of the 26 December revision remain available under [`TwoPoint.Paper`](TwoPoint/MainTheorems.lean). The two versions use different theorem numbering. In particular, the new Theorem 1.4 bounds factorial measures of arbitrary Borel sets. The previous Theorem 1.4 concerned bounded normalized shifts.

## Results in the revision

The names in the table are in `TwoPoint.Uniform`. The [combined statement](TwoPoint/UniformStatements.lean) spells out the quantifiers, closed intervals, expected counts, overlap length and lower examples. Each result is also available separately.

| Paper | Result | Lean |
| --- | --- | --- |
| Proposition 1.1 | One location and expected count | [`proposition11`](TwoPoint/UniformTheorems.lean#L12) |
| Theorem 1.2 | Two locations, different labels, overlap and inverse separation | [`theorem12`](TwoPoint/UniformTheorems.lean#L18) |
| Corollary 1.3 | Microscopic through macroscopic separation | [`corollary13`](TwoPoint/UniformTheorems.lean#L27) |
| Theorem 1.4 | First and second factorial measures | [`theorem14`](TwoPoint/UniformTheorems.lean#L34) |
| Corollary 1.5 | Full-spectrum gaps and simplicity | [`corollary15`, `corollary15_simple`](TwoPoint/UniformTheorems.lean#L44) |
| Corollary 1.6 | Affine relations with bounded slope | [`corollary16`](TwoPoint/UniformTheorems.lean#L50) |
| Proposition 1.7 | Lower examples in three regimes | [`proposition17`](TwoPoint/Sharpness.lean#L63) |

For independent fair signs, [`Signs.bernoulli_obstruction`](TwoPoint/TripleKernel.lean) explains why an exponential remainder is necessary. In dimension $n\ge3$, the first three rows agree with probability $2^{1-2n}$. On that event zero occurs at least twice in the spectrum.

## Where to read the proofs

1. [Theorem 2.1](TwoPoint/Theorem21.lean) controls weighted restrictions of solution spans of arbitrary fixed order. [Proposition 3.2](TwoPoint/WeightedRestriction.lean) and the [joint estimate with translations](TwoPoint/JointFamily.lean) give the characteristic-function bounds.
2. [Lemma 2.3](TwoPoint/Lemma23.lean) gives the conditional estimate in dimensions one and two, with a shared exceptional set. [SchurCoordinates](TwoPoint/SchurCoordinates.lean) identifies its quadratic forms with the spectral sums. The main proof needs only [one scale in dimension two](TwoPoint/RegularValues.lean).
3. [UniformInput](TwoPoint/UniformInput.lean) proves the Fourier estimate and the disjoint-window estimate. [FactorialReduction](TwoPoint/FactorialReduction.lean) passes to arbitrary Borel sets. [RevisedResults](TwoPoint/RevisedResults.lean) shows how this gives the upper bounds. [UniformTheorems](TwoPoint/UniformTheorems.lean) supplies all the inputs.
4. [SignGroups](TwoPoint/SignGroups.lean) and [TripleEvent](TwoPoint/TripleEvent.lean) count the independent sign choices. [UniformTransfer](TwoPoint/UniformTransfer.lean) and [Transfer](TwoPoint/Transfer.lean) give change-of-law identities for independent upper triangles.

**Scope.** Several arguments differ from the paper. In §§4–5 a positive polynomial times a Gaussian replaces the smooth cutoff, with a different balance of volume growth and Fourier decay. In §6 a block resampling argument proves the geometric conclusion directly. The exact smooth-cutoff statements of Proposition 4.2 and Lemma 4.3 and the separate moment-convergence statement of Lemma 6.2 are not claimed as standalone theorems. [STATUS.md](STATUS.md) describes the alternatives. The formalization of §1 has no unproved analytic or probabilistic inputs.

## Model and conventions

[EntryLaw](TwoPoint/Model.lean) gives the common centered, variance-one entry distribution and the moment bounds in (1.1). The symmetric matrix uses an independent coordinate for each upper-triangular entry. Extra lower-triangular product coordinates are ignored. The sample includes the dimension and entry law, so uniform constants can be chosen before either one.

In spacing coordinates, eigenvalues, shifts and affine offsets are multiplied by $\sqrt n$. [OriginalWindows](TwoPoint/OriginalWindows.lean) translates window events back to the original eigenvalue units. [LeastShift](TwoPoint/LeastShift.lean) and [Singular](TwoPoint/Singular.lean) identify the actual Mathlib singular values, including multiplicities. The gap over an empty index set is positive infinity. The two-dimensional metric is the maximum norm. The factorial-measure bounds use extended nonnegative reals to include infinite volumes.

## Verify

With Lean and Lake installed through elan, run these commands from the repository root.

```sh
lake exe cache get
python3 verify.py
```

Alternatively, `python3 verify.py --packages /path/to/.lake/packages --jobs 5` uses an existing built checkout with the pinned dependencies. The script builds all local sources from scratch in a temporary directory, treats warnings as errors, checks import coverage, runs [Audit.lean](Audit.lean) and records a source digest. It rejects new axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

To run the independent [kernel replay](ReplayCheck.lean), first build the library in the project directory.

```sh
lake build
lake env lean Audit.lean
lake env lean --run ReplayCheck.lean
```

The [audit](VERIFICATION.txt) covers 4,814 entries in 456 modules. The [replay](KERNEL_REPLAY.txt) checks 4,808 distinct declarations against Mathlib after comparing the types and bodies of duplicate generated declarations. The offline [proof explorer](ProofGuide.html) indexes source-level declarations and their dependencies. Download it and open the file locally.

To inspect the assumptions in Lean, put the following in a file in this project.

```lean
import TwoPoint
#check TwoPoint.Uniform.statements
#print TwoPoint.Uniform.Statements
#print axioms TwoPoint.Uniform.statements
#check TwoPoint.Uniform.theorem14
#check TwoPoint.Uniform.theorem21
#check TwoPoint.Uniform.lemma23
#print TwoPoint.Uniform.SchurEstimates
#check TwoPoint.Uniform.Fresnel.lemma31_lists
#check TwoPoint.Uniform.proposition32
```
