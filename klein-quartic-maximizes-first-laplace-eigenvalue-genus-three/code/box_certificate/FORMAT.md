# One certificate for seven omitted pairs

The witness file is a single binary partition of the initial twelve-dimensional cell. It uses the same center, row normalization, circuits and thresholds as the real-valued Lean definitions in BoxChart, BoxCertificate and BoxCover. The second missing triangle can be any of 1, 3, 4, 5, 6, 7 and 8 when the first missing triangle is 0. These are the seven representatives after subtracting six from the original cycle labels.

The common partition has 47,259 nodes and maximum depth 70. The 23,630 leaves consist of 77 target cells and 23,553 exclusions. Among these exclusions, 1,099 need a group of two or more certificates. There are 24,729 dual certificates and 99,041 row occurrences in total.

## Replay

Run `bash check.sh` with a C++17 compiler. The default checks the complete witness and five negative controls. Use `bash check.sh --regenerate` to repeat the floating-point search as well. If another platform chooses different witnesses, the script independently checks the regenerated file. The saved tree remains untouched.

The floating-point simplex in propose.cpp guides the search for multipliers and split coordinates. It first tries rows available for a single missing triangle. When the resulting witness uses a row unavailable in one of the seven cases, it seeks a common alternative, then adds certificates for uncovered cases as needed. To reduce the tree size, the search tries one bisection along each sufficiently wide coordinate. It favors splits with more immediately excluded children and breaks ties using the signed residual of the linear program. On excluded cells it also tries deleting one row at a time and reoptimizing the remaining weights. These heuristics affect only the cost of verification.

Affine inequalities in the real proof are unnormalized and use displacement from the cell center. The producer reverses the positive row normalization before rounding the multipliers. The box walls need no explicit multipliers because the replay evaluates the support over the entire cell.

## File format

Read the nonnegative integers in lean/data/box_certificate.txt as a preorder stream. Whitespace separates numbers. The exact root is the binary center plus the interval [−0.00332, 0.128] on each of the first six coordinates, and [−6, 6] on the last six. The binary center uses the rational 8862963027921551 / 18014398509481984 for the twists and four times that rational for the half-lengths.

* 0 through 11 split the indicated coordinate at its exact midpoint. The lower subtree precedes the upper one. Both child intervals are closed.
* 12 claims the entire cell lies within 0.0299 of the first six reference coordinates and within 0.0499 of the last six.
* 13 starts a group. The next integer k gives the number of ordinary dual certificates that follow.
* 13 + n for n from 1 to 13 starts one ordinary certificate. Read n pairs of row index and positive integer multiplier. Index 2i selects the upper inequality for circuit i and 2i + 1 selects its lower inequality. Circuit indices run from 0 through 14. An upper inequality is available only when its circuit is retained.

A group must cover every one of the seven cases. A certificate covers a case only when each row is available. For each certificate with affine rows (aⱼ, bⱼ), weights wⱼ, and cell half-widths rᵢ, the test is

    ∑ⱼ wⱼ bⱼ + ∑ᵢ rᵢ |∑ⱼ wⱼ aⱼᵢ| < 0.

The verifier rescales multirow certificates by 10⁻¹⁸ and takes a singleton's multiplier to be one, which preserves the sign. The largest certified upper endpoint under this convention was −19154702 / 17592186044416. Every checked dual inequality is therefore strict.

## Independent arithmetic

The C++ replay uses signed integer endpoints with denominator 2⁴⁴. Arithmetic products and scaled numerators use 128-bit integers. Every conversion to a narrower endpoint checks the range. The decoder checks the root, the subtree geometry, the cuff guard, the target boxes and coverage of all seven cases. It verifies that the stream ends exactly after the tree.

The verifier uses the sum and difference formulas for the logarithmic seam gradients and evaluates the seam factors by integer square-root bisection. For exponentials with |x| ≤ 20, Taylor expansion of exp(x/64) through degree 15 has absolute error at most 2(5/16)¹⁶ / 16! < 2⁻⁴⁴. Enlarge by that grid unit before six squarings. For logarithms, reduce to [1/2,2], use w = (x−1)/(x+1) and the odd series through degree 31. Its absolute remainder is at most 2 / (33 · 3³³ · (1−1/9)) < 2⁻⁴⁴. The same calculation encloses log 2.

The C++ verifier is an independent cross-check. Its execution is separate from any Lean theorem. See the main proof status for the exact declarations that have been checked in Lean and the geometric assumptions that remain.
