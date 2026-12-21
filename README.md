# Identity amplification of completely positive maps in Schatten norms: Lean formalisation

Wren Aquila, December 2026

This Lean 4 project accompanies the paper
"Identity amplification of completely positive maps in Schatten norms" by
Wren Aquila ([PDF and source](https://github.com/wrenaquila7-sys/papers)). It
formalises Theorem 1 and Corollary 2 of the paper, Lemma 6 in a real form and
Lemma 4 for global maximizing pairs.

## Setting

The declarations are in the `IdAmp` namespace, except the restatements in
`Restated`. The files are in [IdentityAmplification/](IdentityAmplification),
and the root file [IdentityAmplification.lean](IdentityAmplification.lean)
imports all of them. The definitions behind Theorem 1 and Corollary 2 are in
[WatrousStatement.lean](IdentityAmplification/WatrousStatement.lean) and
[SchurStatement.lean](IdentityAmplification/SchurStatement.lean).

- **Matrices.** `Mat n` is the type of complex matrices indexed by a finite
  type `n` ([Basic.lean](IdentityAmplification/Basic.lean)).
- **Schatten norms.** `schatten r Z` is computed from the singular values of
  `Z` (`singular`, the square roots of the eigenvalues of `Z* Z`) with the
  unnormalised trace: it is `(sum_i s_i^(1/r))^r` for `r > 0` and the largest
  singular value, the operator norm, for `r = 0`. So `r = 1/p`, and `r = 0`
  stands for `p = infinity`.
- **Induced norms.** `induced r t T` is the supremum of
  `schatten t (T Z) / schatten r Z` over all nonzero complex matrices `Z`,
  that is `||T||_{p->q}` with `r = 1/p` and `t = 1/q`. The order condition
  `1 <= p <= q <= infinity` reads `0 <= t <= r <= 1`.
- **Kraus maps.** `kraus A Z = sum_j A_j Z A_j*` for a finite family `A` of
  rectangular complex matrices, which may be empty.
- **Complete positivity.** For a complex-linear map
  `T : Mat n ->l[C] Mat m`, `amplify d T` applies `T` to each block of a
  matrix indexed by `d x n`, so it is `id_d (x) T` with the `d` coordinate
  first. The paper writes `Phi (x) id_d`. The two differ by a permutation of
  indices, which does not change Schatten norms. `CP T` means that
  `amplify d T` maps positive semidefinite matrices to positive semidefinite
  matrices for every finite type `d`.
- **Schur multipliers.** `schur C T` is `amplify d T` with its `(a, b)` block
  multiplied by `C a b`, that is Schur multiplication by `C` tensored with
  `T`, the `d` coordinate first.

Two checks of these definitions are in
[Restated.lean](IdentityAmplification/Restated.lean): for a nonnegative
diagonal matrix `schatten r` is the `l^(1/r)` norm of its diagonal, and the
largest diagonal entry at `r = 0` (`schatten_diag`, `schatten_diag_pos`,
`schatten_diag_zero`), and the identity map has induced norm one at equal
orders (`induced_identity`).

## Statements

1. **Theorem 1** (`block_formula : BlockFormula`). Let `iota` be a nonempty
   finite type of blocks, and for each block `i` let `H i` and `K i` be
   nonempty finite types. The input and output indices are `Sigma i, H i`
   and `Sigma i, K i`. Let `A` be a finite family of Kraus operators, possibly
   empty, with `A j a b = 0` whenever `a` and `b` lie in different blocks. The
   off-diagonal maps `Phi_ij` are not restricted. Then for every
   `0 <= t <= r <= 1`

       induced r t (kraus A) = sup_i induced r t (kraus A_ii),

   where `A_ii` are the diagonal blocks of the operators. This is (1) of the
   paper for every `1 <= p <= q <= infinity`. In the letters `p` and `q`:
   `Restated.theorem1_finite` for `1 <= p <= q < infinity` and
   `Restated.theorem1_qinf` for `q = infinity` and every `1 <= p <= infinity`.

2. **Corollary 2** (`amplification_formula : AmplificationFormula` and
   `schur_formula : SchurFormula`). Let `n`, `m` and `d` be nonempty finite
   types and let `T : Mat n ->l[C] Mat m` be complex-linear with `CP T`. Then
   for every `0 <= t <= r <= 1`

       induced r t (amplify d T) = induced r t T,

   which is (2) of the paper, and for every positive semidefinite `C : Mat d`

       induced r t (schur C T) = (sup_i Re C i i) * induced r t T,

   which is (3). The passage from complete positivity to a Kraus
   representation is part of the proof (`CP.kraus`; it uses positivity of
   `amplify n T` only). `identity_formula : IdentityFormula` is (2) for a map
   given by Kraus operators, and `CP_channel` shows that every Kraus map is
   completely positive. In the letters `p` and `q`, for
   `1 <= p <= q < infinity`: `Restated.corollary2_id` and
   `Restated.corollary2_schur`.

3. **Lemma 6, in a real form** (`strict_comparison : StrictComparison`, in
   [ComparisonStatement.lean](IdentityAmplification/ComparisonStatement.lean)).
   The pairing `b` is any real bilinear form on `I -> R` and `J -> R` for
   finite types `I`, `J`, and the spaces carry diagonal base weights
   `h, m > 0`, with `quad h x = sum_i h_i x_i^2`. Let `alpha, beta > 0` with
   `alpha beta < 1`; there is no restriction `alpha <= 1`. Let `u, v > 0`.
   Suppose that `2 b(x, y) <= quad h x + quad m y` for all `x, y`, and that
   the same bound holds with the weights `h g(A_alpha(u))`, `m g(A_beta(v))`,
   and with `h g(B_alpha(u))`, `m g(B_beta(v))`, which are the two block
   inequalities (11). Then for `(x, y) != 0`

       2 b(x, y) < quad (h / Q_1) x + quad (m / Q_2) y,

   with `Q_1 = u^(1-alpha) d_alpha(u)` and `Q_2 = d_beta(v)` as in the paper.
   With `h = m = 1` and complex vectors written in real coordinates this gives
   (12) of the paper. That step is not formalised.

4. **Lemma 4, for global maximizing pairs** (`mixed_estimate : MixedEstimate`,
   in [PairStatement.lean](IdentityAmplification/PairStatement.lean)). It is
   stated for a complex bilinear form `L` on `Mat n` and `Mat m` with the two
   properties of the trace form of a completely positive map that the proof
   uses (`PositiveForm`: the adjoint identity and the two-square inequality),
   in eigenbases of the two tests, with the maximum normalised to 1
   (`Maximum`): `1 < s`, `1 < t`, `(s - 1)(t - 1) < 1`, the tests are the
   diagonal matrices of nonnegative vectors `x` and `y` with
   `sum_i x_i^s = sum_j y_j^t = 1`, `L` takes the value 1 at them, and
   `Re L(U, V)` is at most the product of the Schatten `s` and `t` norms for
   all Hermitian `U` and `V`. For nonzero `U` and `V` whose nonzero entries
   lie on the support of `x` and `y` respectively, with
   `sum_i x_i^(s-1) U_ii = 0` and `sum_j y_j^(t-1) V_jj = 0`,

       |L(U, V)|^2 < (sum_ij x_j^(s-2) |U_ij|^2) (sum_ij y_i^(t-2) |V_ij|^2).

   For the trace form `L(U, V) = Tr(T(U) V)/M` of a completely positive map
   `T`, normalised by its maximum `M`, this is (6) of the paper at a global
   maximizing pair: the paper's pairing `Lambda(U*, V)/M` is `L` evaluated at
   the entrywise conjugate of `U`. Singular tests are allowed. The paper
   states Lemma 4 at local maxima with invertible tests.

## Declarations

| Declaration | File | Statement |
| --- | --- | --- |
| `block_formula` | [Blocks.lean](IdentityAmplification/Blocks.lean) | Statement 1 (`BlockFormula` in [WatrousStatement.lean](IdentityAmplification/WatrousStatement.lean)). |
| `amplification_formula` | [Identity.lean](IdentityAmplification/Identity.lean) | Statement 2, identity (2) (`AmplificationFormula` in [SchurStatement.lean](IdentityAmplification/SchurStatement.lean)). |
| `schur_formula` | [Schur.lean](IdentityAmplification/Schur.lean) | Statement 2, identity (3) (`SchurFormula` in [SchurStatement.lean](IdentityAmplification/SchurStatement.lean)). |
| `identity_formula` | [Identity.lean](IdentityAmplification/Identity.lean) | Identity (2) for Kraus maps (`IdentityFormula` in [WatrousStatement.lean](IdentityAmplification/WatrousStatement.lean)). |
| `CP.kraus` | [Choi.lean](IdentityAmplification/Choi.lean) | A completely positive map is a Kraus map with finitely many operators. |
| `CP_channel` | [BlockAction.lean](IdentityAmplification/BlockAction.lean) | Every Kraus map is completely positive. |
| `strict_comparison` | [Comparison.lean](IdentityAmplification/Comparison.lean) | Statement 3 (`StrictComparison` in [ComparisonStatement.lean](IdentityAmplification/ComparisonStatement.lean)). |
| `mixed_estimate` | [Mixed.lean](IdentityAmplification/Mixed.lean) | Statement 4 (`MixedEstimate` in [PairStatement.lean](IdentityAmplification/PairStatement.lean)). |
| `selects_block` | [Selection.lean](IdentityAmplification/Selection.lean) | At a global maximizing pair, for projections `P`, `Q` with `L(PU, V) = L(U, VQ)` that respect the supports, the masses `Tr(P X^s)` and `Tr(Q Y^t)` are both 0 or both 1 (`SelectsBlock` in [PairStatement.lean](IdentityAmplification/PairStatement.lean)). |
| `induced_eq_gain` | [Induced.lean](IdentityAmplification/Induced.lean) | For a Kraus map `T`, `induced r t T` equals the supremum of `Re Tr(T(X) Y)` over positive `X`, `Y` with `schatten r X = schatten (1 - t) Y = 1`, which is attained (`gain_attained` in [Gain.lean](IdentityAmplification/Gain.lean)). |
| `Restated.theorem1_finite`, `Restated.theorem1_qinf` | [Restated.lean](IdentityAmplification/Restated.lean) | Statement 1 in the letters `p` and `q`. |
| `Restated.corollary2_id`, `Restated.corollary2_schur` | [Restated.lean](IdentityAmplification/Restated.lean) | Statement 2 in the letters `p` and `q`. |

The root file [IdentityAmplification.lean](IdentityAmplification.lean) lists
these and further results with `#check`.

## What is not formalised

Theorem 3 of the paper, Lemma 4 at local maxima, Corollary 5, Section 4
(Theorem 7, Lemma 8 and Corollary 9), Section 5 (Proposition 10), the
examples in Section 1, and the passage from the real form of Lemma 6 to its
statement for complex vectors and the operator norm.

## The formal proof

The proof of Theorem 1 follows Sections 2 and 3 of the paper in outline. It
adds a small multiple of `sum_i Tr(Pi_i Z) Gamma_i`, takes a global positive
maximizing pair, shows with an additive form of the strict mixed estimate that
only one block carries mass, removes the perturbation and passes to the
boundary orders by continuity. Before that, the supremum over all nonzero
complex inputs is shown to equal the maximum of the pairing over positive unit
tests, which is attained (`induced_eq_gain`, `gain_attained`). The second
variation is computed entrywise in an eigenbasis of the test, with no
distinct-eigenvalue or invertibility assumption.

For Lemma 6 the formal proof takes its own route. It works in the two
original spaces, without the isometries of Section 3.2 of the paper, and it
proves inequality (17) from an integral representation of real powers and a
variational inequality, in place of Loewner's theorem and operator Jensen.

## Build

With [elan](https://github.com/leanprover/elan), git and curl installed, run
the following commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
```

The first command downloads precompiled Mathlib files to save build time.
The second builds all 65 modules of the project. elan reads `lean-toolchain`
and Lake reads `lake-manifest.json` to select the versions below. The build
prints no warnings (it also passes `lake build --wfail`). Some files print
the axioms of their main theorems with `#print axioms`, and the root file
prints statements with `#check`.

- Lean 4.36.0, toolchain `leanprover/lean4:v4.36.0`
- Mathlib at revision
  [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842),
  the commit that moved Mathlib to Lean 4.36.0

## Replay

The tools below are part of the Lean toolchain. After the build, the first
command writes the theorems with everything they depend on to a file of about
370 MB. The second replays that file in the Lean kernel from an
empty environment.

```sh
lake env leanexport IdentityAmplification -- IdAmp.block_formula IdAmp.amplification_formula IdAmp.schur_formula IdAmp.strict_comparison IdAmp.mixed_estimate Restated.theorem1_finite Restated.theorem1_qinf Restated.corollary2_id Restated.corollary2_schur > amplification.export
lake env leanchecker --from-export amplification.export
```

The axioms used by a declaration can be printed with

```sh
printf 'import IdentityAmplification\n#print axioms IdAmp.block_formula\n' > Axioms.lean
lake env lean Axioms.lean
```

This prints `propext`, `Classical.choice` and `Quot.sound`, the three standard
axioms of Lean. The same commands apply to the other declarations, which are
all imported by `IdentityAmplification`.

## Licence

The files of this project are by Wren Aquila and are released under the
Apache License 2.0 ([LICENSE](LICENSE)).
