Ancillary files for the paper

    Rota's basis conjecture with six percent excess
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean verifies the full six-percent theorem for sufficiently large ranks. No additional frequency condition is needed.

FILES

    rota_small_excess.tex and rota_small_excess.pdf
        Standalone manuscript source and rendered paper.
    ../README.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.
    ../RotaSmallExcess/Six.lean
        sixPercent and crossingPlacement.
    ../RotaSmallExcess/Adaptive.lean and ../RotaSmallExcess/Carry.lean
        Two rounding potentials and the prefix induction.
    ../RotaSmallExcess/PackedFull.lean
        packedExcess and the conditional reduction sixOfCrossings.
    ../RotaSmallExcess/SampledFull.lean
        sampledExcess and sampledProfile.
    ../RotaSmallExcess/Full.lean
        activeExcess, ordinaryExcess and the earlier rotaSmallExcess theorem.
    ../RotaSmallExcess/Ordinary.lean and ../RotaSmallExcess/Crossing.lean
        Placement and the numerical estimates for the crossing argument.
    ../Audit.lean, ../lean-toolchain, ../lakefile.toml and ../lake-manifest.json
        Public declarations checked, Lean version and dependency pins.

HOW TO REPRODUCE

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

lake exe cache get
python3 scripts/verify.py

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are propext, Classical.choice and Quot.sound.

Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_constants.py
python3 -B scripts/check_cutoffs.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_small_excess.tex || exit 1
done

LICENSE

The paper (TeX and PDF) is licensed under Creative Commons Attribution 4.0
International. See paper/LICENSE. The Lean code and Python checks are
licensed under the Apache License 2.0. See LICENSE in the top directory.
