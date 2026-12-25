# Rota's basis conjecture with six percent excess

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

[Paper](paper/rota_small_excess.pdf) · [TeX source](paper/rota_small_excess.tex) · [Verification](#status)

For sufficiently large rank $n$, Lean verifies an exact rearrangement into basis columns whenever the union of the input bases meets at most $1.06n$ parallel classes.

## How the construction works

At rank $10{,}000$, the six-percent threshold allows 10,600 classes. This illustrates the hypothesis only. The theorem gives no explicit starting rank. The construction coordinates rare labels with their target columns, then uses a triangle decomposition to finish the remaining cells.

## Related work

Lin allows $10^{-6}n$ extra classes. The prior Lean theorem allows $0.02n$. We prove the $0.06n$ bound with adaptive rounding at the last cutoff. See [Lin, Rota's basis conjecture with a linear bound on the excess of parallel classes](https://hexagonmath.org/pdf/2612.01761v1).

## Formal statement

The declaration in [RotaSmallExcess/Six.lean](RotaSmallExcess/Six.lean) reads

~~~lean
theorem sixPercent :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 53*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j)))
~~~

The complete statement and proof live in the linked file. [Audit.lean](Audit.lean) checks the exported declarations.

The earlier [sampling argument](RotaSmallExcess/Sampling.lean) deletes equally many rows and columns. The sample controls the loss at every label and every remaining row and column. The [cutoff argument](RotaSmallExcess/SampledCutoff.lean) bounds the total deficit from below if all cutoffs fail. With $q$ extra classes, the total deficit is exactly $qn$. Failure would force $0.7692qn\ge 0.0247n^2$, impossible for $q\le 0.032n$.

The earlier $37n/36$ proof counts only active vertices in the matching step. Edges to inactive vertices may be added temporarily because neither neighbourhood being matched includes them. With $N$ active labels and minimum degree $D$, the matching needs $2(N-D)\le D$. We use $D\ge .76896N$. For $36q\le n$, take $B=23104(n+q)/123104$ and $\delta=.23104$ in the earlier cutoff argument. Then $2qn+(1+\delta)(B-q)^2\le 2\delta nB$ and $B\le\delta(n+q-B)$. This supplies the cutoff without the nonuniform sample.

## Earlier sufficient conditions

Write $n+q$ for the number of parallel classes. Suppose $72q\le 5n$. The theorem [sampledProfile](RotaSmallExcess/SampledFull.lean) suffices if some nonnegative integers $t,D$ satisfy all three tests.

1. At most $q+t$ classes are absent from more than $D$ rows.
2. $t\le .1778n$ and $q+t\le .2308n$.
3. $(n-D)(n-2t)\ge .7692(n-t)n$.

The earlier theorem [ordinaryExcess](RotaSmallExcess/Full.lean#L154) gives an exact square for sufficiently large $n$ whenever there are integers $k\ge q$ and $D\ge0$ with the following two properties.

1. At most $k$ classes are absent from more than $D$ rows.
2. Both $k$ and $D+k-q$ are at most $.2308(n-k+q)$.

For example, at six percent excess one may take $k=q$ and $D=\lfloor.2308n\rfloor$ if at least $n$ classes each occur in at least $.7692n$ rows.

## Proof of the six-percent theorem

[Initial placement](RotaSmallExcess/Placement.lean#L261) now works for any set of at most $n/12$ labels. In the mass-balancing proof, take a smallest set of weight above the lightest column weight $t$. Either the set is a singleton of weight at most $1/8$, or its weight is at most $2t$ by minimality. This keeps column loads at most $1/4$. [Ordinary placement](RotaSmallExcess/Ordinary.lean#L70) extends the initial placement to the $k$ least frequent labels for every $12k\le5n$.

[Crossing.lean](RotaSmallExcess/Crossing.lean) proves the numerical estimates for the two preselection budgets, the cut for the regular factor, the crossing probability and mean bounds, the surviving occupancy inequality and both Hall inequalities in (4) with slack at least $.0005$. For the [ordinary budget](RotaSmallExcess/OrdinaryBudget.lean), Lean sums a polynomial lower bound on the cost of failed cutoffs. The extra cost of keeping the discarded deficits above the largest residual deficit $p$ is bounded using a squared positive part. At the special cutoff only the total residual deficit is needed. These estimates give a [cutoff for every sorted deficit profile](RotaSmallExcess/Profile.lean).

The [regular factor](RotaSmallExcess/Factor.lean) follows by assigning copies of each requested row to distinct columns under a capacity constraint. The cut inequality gives the required assignment. The next steps use a separate route to the simultaneous quotas in §2.2.

1. [Sample a common set of reserve cells](RotaSmallExcess/CellSample.lean) and [control all factor degrees](RotaSmallExcess/Thin.lean). The sampling probability is 0.001. Each factor of degree at least $0.08n$ yields $\lfloor10^{-12}n\rfloor$ [cell-disjoint matching options](RotaSmallExcess/Options.lean). Each option can leave at most $\lfloor10^{-5}n\rfloor$ rows unmatched.
2. [Add a token for each unit of quota](RotaSmallExcess/Quota.lean). The weighted rounding theorem for total matching size now limits how many labels can have a large shortfall.
3. [Repair those labels in the reserve](RotaSmallExcess/Reserve.lean). For each such label, each occupied reserve cell can spoil at most one edge across all options. Averaging gives a large matching after conflicts are removed.

The theorem [Packing.realPacking](RotaSmallExcess/DeletedPacking.lean) combines these steps. Each ordinary hyperedge uses one cell, two requests and one quota token. The [weight calculation](RotaSmallExcess/Packing.lean) and [projection to cell sets](RotaSmallExcess/SelectCells.lean) give simultaneous preselection for the real quotas in §2.2. With $T\ge .17n$, each label must have request sets of equal size $h_i\ge .769T$ on the two sides, each requester must miss at most $.231T$ neighbours, and the nonnegative targets must satisfy $s_i+.0001n\le h_i$ and $\sum_i s_i\le .380T^2$. The result supplies at least $s_i-.00002n$ cells for every label. No cell or request is repeated. This alternative proof uses the vendored total-size rounding theorem.

[OrdinaryBudget.cutoffPacking](RotaSmallExcess/BudgetPacking.lean) combines the cutoff and preselection theorems. For every integer deficit profile at $50q\le 3n$, either the ordinary sampling test succeeds or there is a cutoff at which any deleted square meeting the explicit sampling and occupancy hypotheses admits simultaneous preselection. The verified savings exceed the threshold in (1) by at least $.00003n$.

[GoodSplit.solve](RotaSmallExcess/FinishSplit.lean) completes the graph after preselection and the prescribed deletions. The [ordinary split](RotaSmallExcess/OrdinarySplit.lean) supplies the required degree bounds at the ordinary cutoff. The [crossing condition](RotaSmallExcess/Frontier.lean) requires more than $.2308n$ labels of deficit above $.2306n$, so it forces $qn > .2308\cdot .2306n^2$. This proves the unconditional bound $q\le .05322248n$.
For all profiles up to six percent, the [crossing placement](RotaSmallExcess/Six.lean) supplies the missing split.

1. [Census](RotaSmallExcess/Census.lean) turns the integer deficit profile into bounds on request frequencies and total row and column loads. [Schedule](RotaSmallExcess/Schedule.lean) interpolates a linear lower fraction against a constant upper fraction to meet the exact quota.
2. [Adaptive rounding](RotaSmallExcess/Adaptive.lean) controls neighbourhood counts with a degree-six potential and cumulative discrepancies with a degree-four potential. This allows the next tests to depend on all earlier matchings.
3. [Control](RotaSmallExcess/Control.lean) maintains occupancy bounds. [Triple](RotaSmallExcess/Triple.lean) and [Margins](RotaSmallExcess/Margins.lean) match the three blocks for the next label.
4. [Carry](RotaSmallExcess/Carry.lean) iterates the construction and proves the required split. [Six](RotaSmallExcess/Six.lean) applies the reduction to all sufficiently large matroid inputs.

## Status

Lean verifies the full six-percent theorem for sufficiently large ranks. No additional frequency condition is needed. The unrestricted conjecture remains open in this work.

Lean 4.36.0 checked the main theorem. The audit checked 202 declarations and replayed 218 modules in the kernel. Both numerical diagnostics passed. Independent mathematical review is pending.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools. See the [vendored sources and attribution](vendor/README.md) for third-party proof libraries.

## Building

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Run the finite checks with Python 3.10 or later.

~~~sh
python3 -B scripts/check_constants.py
python3 -B scripts/check_cutoffs.py
~~~

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_small_excess.tex || exit 1
done
~~~

## License

The [Apache License 2.0](LICENSE) covers the Lean code and Python checks. See the [vendored sources and attribution](vendor/README.md) for third-party proof libraries.

The authors license the paper (TeX and PDF) under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/). See [paper/LICENSE](paper/LICENSE).
