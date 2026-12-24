# Counting circuit packings by size

Computational supplement to *Counting circuit packings by size* by Lucas Wolff. The scripts compare packing counts on small labeled inputs with direct enumeration and check steps of the constructions. Every proof appears in the paper and is independent of these tests. There is no Lean formalization in this repository.

## Reproduce the checks

Use the Python standard library only. The reference outputs were generated with CPython 3.14.2. Run the following command from the root of a clean checkout of tag `v1.0.0`.

```sh
python3 -B verify.py
```

The runner verifies the SHA-256 manifest, runs each suite with assertions enabled and compares its output line by line with the [reference logs](expected/). To inspect one example, run `python3 -B checks/boundary.py`. Leave Python optimization off. Output ordering and pseudorandom examples can vary between Python versions.

## What the checks cover

| Scripts | Finite tests |
| --- | --- |
| [boundary](checks/boundary.py) | Tests the deletion criterion on all 498 labeled matroids with at most five elements and one additional eight-element example. |
| [matrices](checks/matrices.py) · [transform](checks/transform_checks.py) | Compares histograms, selection, support masks and recovery on small finite-field inputs. |
| [anchors](checks/anchors.py) | Compares original packing coefficients with the counts recovered from optimal anchors on graphs. |
| [field](checks/field_checks.py) · [primal](checks/primal_check.py) | Checks finite-field constructions and prescribed deletions, including a comparison with a different permissible order. |
| [digits](checks/digits.py) · [digit checks](checks/digit_checks.py) | Tests signed encodings and decoding against direct counts. |
| [lift](checks/lift_checks.py) | Checks cycle multiplicities, amplification and interpolation by explicit enumeration. |
| [rings](checks/rings.py) · [cycle checks](checks/cycle_checks.py) | Compares cycle counts, orientations, weights and signs on small examples. |

The tests were developed with generative AI during the research and review process. They do not certify asymptotic bounds, computational hardness or external conjectures.

The companion paper [Kernels and counting for circuit packing below the corank](https://hexagonmath.org/2612.07369v1) counts maximum packings. Its table counts all sizes after deletion. The present work asks for every size on the original labels.
