# Ackelsberg and Richter, Question 16.9: the answer is no

Ackelsberg and Richter ([arXiv:2604.12864](https://arxiv.org/abs/2604.12864), Question 16.9) ask
whether every set of positive integers with upper density 1 is a `d`-essential component. This
project proves in Lean 4 with Mathlib that the answer is no, with an explicit counterexample.

`Challenge.lean` has the statement, `Solution.lean` the proof. Definitions and statement follow
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Proofs and Lean formalization assisted with Claude (Anthropic).

```bash
lake exe cache get
lake build
```

Apache 2.0, see `LICENSE`.
