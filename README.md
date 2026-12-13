# Quantum capacity of the symmetric platypus channel (Lean)

This is the standalone Lean snapshot accompanying [The quantum capacity of the
symmetric platypus channel](https://hexagonmath.org/2612.01542v1), Theorem 1,
and [QIQCOP Zoo op_dfb4aa012543d43a](https://qiqc-op.com/problem/op_dfb4aa012543d43a/).

The channel is the fixed symmetric qutrit-to-qutrit-and-qubit isometry with
columns ((|00\rangle+|11\rangle)/\sqrt{2}, |20\rangle, |21\rangle).
The optimization is over all complex positive semidefinite trace-one inputs
on every finite tensor power. Entropy is in bits. The maximum at block length
(m) equals (m\log_2\phi), where (phi=(1+\sqrt{5})/2), and an explicit
product input attains it. The positive-block regularization is therefore
(\log_2\phi).

- [Challenge.lean](Challenge.lean) contains the independent statement surface
  and two intentional proof placeholders.
- [Solution.lean](Solution.lean) contains the proved statements and connects
  the eigenvalue entropy and literal partial traces to the main proof.
- [PlatypusCapacity.lean](PlatypusCapacity.lean) derives the all-use upper
  bound and attains equality, after the erasure-sector trace theorem.
- [formalization.yaml](formalization.yaml) records sources, scope and
  the predominant AI contribution. No human mathematical validation is claimed.

No spin-alignment conjecture or hypothesis beyond the displayed model is
assumed. There is no claim for asymmetric parameters, for assistance by
another channel, or for the operational coding theorem itself. The final
scope is the exact coherent-information regularization asked for by the Zoo.

## Reproduction

Use Lean v4.35.0-rc2 and the Mathlib revision in the committed Lake manifest.
Run `lake build Solution` and `lake comparator`. The two named Solution
declarations use only `propext`, `Classical.choice` and `Quot.sound`.
A clean independent replay rebuilt all 116 local modules, and Lean and
NanoDa replayed the exported proof. Palomar registration, if any, is separate.

This Lean snapshot is Apache-2.0. It does not change the manuscript's
separate CC BY 4.0 license.
