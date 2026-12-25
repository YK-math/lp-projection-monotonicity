# Volumes of projections of ℓ_p balls

A Lean 4 formalization of the monotonicity in `p` of the normalized volume of the orthogonal projections
of the unit ball of `ℓ_p^n` onto a subspace.

## Result

Let `B_p^n` be the unit ball of `ℓ_p^n`, let `E` be a `k`-dimensional subspace of `ℝ^n`, let `P_E` be the
orthogonal projection onto `E`, and put `R_p(E) = |P_E B_p^n| / |B_p^k|` for `1 ≤ p ≤ ∞`. A *coordinate
subspace* is a subspace spanned by some of the standard basis vectors.

- `LpProj.projection_ratio_strictMonoOn`: if `E` is not a coordinate subspace, then `R_p(E)` is strictly
  increasing in `p ∈ [1, ∞]`.
- `LpProj.projection_ratio_eq_one`: if `E` is a coordinate subspace, then `R_p(E) = 1` for all `p`.
- `LpProj.projection_le`, `LpProj.projection_ge`: `|P_E B_p^n| ≤ |B_p^k|` for `1 ≤ p ≤ 2`, and
  `|P_E B_p^n| ≥ |B_p^k|` for `2 ≤ p ≤ ∞`.
- `LpProj.projection_eq_iff`: for `p ≠ 2` equality holds if and only if `E` is a coordinate subspace.
- `LpProj.ballVol_ne_zero_ne_top`: the denominators are positive and finite.

## Method

Let `1 < r < q`, and let `a_i` be the coordinates of the projections of the standard basis vectors in an
orthonormal basis of `E`. Up to a constant, the volume of `P_E B_r^n` is the integral over `E` of the
largest value of `∏ exp(-|x_i|^r)` over the preimages of a point. An explicit change of variables, the
gradient of a convex function, writes this integral as an integral over `ℝ^k` of a determinant
`det ∑ w_i a_i a_iᵀ` times an exponential. Composing the change of variables with the increasing map `T`
that transports the normalized density of `exp(-|x|^r)` to that of `exp(-|x|^q)` in every coordinate gives a
lower bound for the volume of `P_E B_q^n`. Both determinants are expanded by the Cauchy–Binet formula, and
the terms are compared one by one. The comparison reduces to the inequality `T(x)^q < x^r` for `x > 0`.
The exponents `1` and `∞` are obtained by limits.

This argument was found during the formalization. It is different from the one in the informal manuscript,
which changes one exponent at a time and uses mixed areas of planar convex bodies.

## Relation to earlier work

- For hyperplanes, `k = n - 1`, the monotonicity is a theorem of F. Barthe and A. Naor, *Hyperplane
  projections of the unit ball of ℓ_p^n*, Discrete Comput. Geom. 27 (2002) 215–226.
- P. Nayar and T. Tkocz, *Extremal sections and projections of certain convex bodies: a survey*,
  [arXiv:2210.00885](https://arxiv.org/abs/2210.00885), Section 3.4, write that it is an interesting open
  question to find such a result for all subspaces.
- For `p = 1` the inequality `projection_le` and its equality cases are a theorem of G. Ivanov, *The maximal
  volume of projections of the cross-polytope*, [arXiv:2607.12072](https://arxiv.org/abs/2607.12072).
- For `p > 2` the inequality `projection_ge` also follows from the theorem of M. Meyer and A. Pajor on
  sections, *Sections of the unit ball of L_p^n*, J. Funct. Anal. 80 (1988) 109–123.

The papers of Barthe and Naor and of Meyer and Pajor were consulted only through the survey. A limited
search in December 2026 found no earlier proof of the monotonicity for `1 < k < n - 1`. Priority is not
claimed.

Not formalized: the consequence for intrinsic volumes, the formula for sup-convolutions in terms of mixed
areas, and the results on Prékopa–Leindler integrals, which are in the informal manuscript.

## Files

- `Challenge.lean`: the definitions and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `LpProj/`: the full development, using only Mathlib. `LpProj/Statement.lean` repeats the definitions of
  `Challenge.lean`.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

Volumes on a subspace are normalized by an orthonormal basis. The files `LpProj/Defs.lean`,
`LpProj/Gradient.lean`, `LpProj/BodyVolume.lean` and parts of `LpProj/Projection.lean` are adapted from
[lp-zonoid-rogers-shephard](https://github.com/YK-math/lp-zonoid-rogers-shephard) by the same maintainer.
The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The statement, an informal proof and a note were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) checked them, found the proof that is formalized here, wrote the Lean code, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
