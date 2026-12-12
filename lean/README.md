# Computable towers and bounded row access

All declarations below are in the namespace `LabelTower`. The input is a joined array. Each row comes with a proposition of computability. The reductions use the entries of the array, with no uniform sequence of row indices.

| Mathematical statement | Lean declaration | Source |
| --- | --- | --- |
| Almost order, centered families, and finite fibres | Chain.centered, escape | [TowerCore](TowerCore.lean) |
| One-value conversion and the stable search | Heights.strict, extract_lower | [TowerLabels](TowerLabels.lean) |
| Witness conversion in both directions | witness_equivalence | [TowerRecords](TowerRecords.lean) |
| Strictification with exact nesting | strictify_nested, strictify_equivalence | [TowerSets](TowerSets.lean) |
| Four parts of McDonald 5.1, Theorem 1 | McDonald | [TowerUniform](TowerUniform.lean) |
| Any nondecreasing computable unbounded schedule | arbitrary_slow | [TowerCost](TowerCost.lean) |
| Existence of towers and diagonal pseudointersections | strict_exists, uniform_pseudo | [TowerExist](TowerExist.lean) |
| Sparse gaps, masks, and a direct uniform lower bound | gaps, constant_near_zero, width_diverges | [TowerGap](TowerGap.lean), [TowerMask](TowerMask.lean), [TowerBarrier](TowerBarrier.lean) |
| Local constancy and avoidance of countably many boundaries | stable_limit, regular_mask | [TowerGeneric](TowerGeneric.lean) |
| Disjoint blocks in a putative cylinder of success | Attempt.force_many, Attempt.good_thin | [TowerCylinder](TowerCylinder.lean) |
| Countable boundary cover and simultaneous avoidance | Attempt.boundary_cover, separation | [TowerSeparation](TowerSeparation.lean) |
| Partial decision trees, both targets, Theorem 2 | no_bounded_recovery | [TowerDecision](TowerDecision.lean) |

## Representation and scope

The Boolean input mask controls whether row i is the original row of a fixed strict tower or the full set. A partial binary tree has a failure leaf and a depth bound per procedure. The depth bound is shared by its output positions. For a mask with finitely many ones, a procedure whose values all exist must give a jointly computable output. The proof uses this condition only once it has shown that every computation succeeds throughout a cylinder. The translation of an ordinary oracle program with a row cap into these partial trees is given in Section 4 of the paper. It uses classical decisions about divergence, so no effective compilation of a program to finite trees is claimed.

Proposition 6 is formalized as a certificate theorem for total operators computable at the full input. The paper explains the passage from a program total on legal inputs. Section 2 also notes the relativization of the positive results. The Lean files use unrelativized Mathlib computability.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 44 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

