# Three-block ADMM with an identity third block can fail to converge, in Lean 4

A machine-checked Lean 4 proof of Theorem 2.1, Proposition 4.1 and Corollary 4.2 of Kenan Xu and Xiangfeng Wang, [*AI-Assisted Discovery and Construction of a Counterexample to the Convergence of Three-Block ADMM with the Identity Matrix as Its Third Constraint Block*](https://arxiv.org/abs/2608.14396) (arXiv:2608.14396, 2026).

**Registered on Palomar** as [PALOMAR-2026-11-30-000022](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000022&version=1): version 1 is release v1.1.0 (commit `38db56e`, Theorem 2.1, Proposition 4.1 and Corollary 4.2). It was registered after Palomar's mechanical verification with `lake comparator` and its automated review of the statements.

The alternating direction method of multipliers (ADMM) converges for two blocks of variables. Its direct extension to three blocks can diverge (Chen, He, Ye and Yuan, 2016), but, as Xu and Wang note, the examples of that paper do not have the identity as the third block of the constraint. That case arises whenever an inequality constraint is rewritten with a slack variable, and Xu and Wang say it was unresolved. Xu and Wang give a quadratic program

> minimise ½ xᵀQ₁x + ½ yᵀQ₂y subject to x + y + z = b̄, z ≥ 0,

with x, y, z in ℝ², positive definite Q₁ and Q₂, and rational data, on which the method with penalty parameter 1 has a periodic sequence of minimal period 66 that never reaches the solution. So the method can fail to converge even when the first two objective blocks are strongly convex quadratics and every block of the constraint is the identity.

Version 1.1.0 adds the paper's Proposition 4.1 and Corollary 4.2: a second quadratic program, in ℝ³, on which a cycle of period 23 **attracts every sequence started in an open set of states**, also after a change of variables that makes all three constraint blocks the identity. So the failure is not confined to one starting point.

```lean
-- F x = ½ xᵀQ₁x,  G y = ½ yᵀQ₂y,  res x y z = x + y + z - b̄
noncomputable def L (x y z lam : V) : ℝ :=
  F x + G y - dot lam (res x y z) + dot (res x y z) (res x y z) / 2

def Nonneg (z : V) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2

/-- One sweep, in the order x, y, z, λ. A state is (x, y, z, λ). -/
def IsStep (w w' : State) : Prop :=
  (∀ u : V, L w'.1 w.2.1 w.2.2.1 w.2.2.2 ≤ L u w.2.1 w.2.2.1 w.2.2.2) ∧
  (∀ u : V, L w'.1 w'.2.1 w.2.2.1 w.2.2.2 ≤ L w'.1 u w.2.2.1 w.2.2.2) ∧
  (Nonneg w'.2.2.1 ∧
    ∀ u : V, Nonneg u → L w'.1 w'.2.1 w'.2.2.1 w.2.2.2 ≤ L w'.1 w'.2.1 u w.2.2.2) ∧
  w'.2.2.2 = w.2.2.2 - res w'.1 w'.2.1 w'.2.2.1

def IsADMMSeq (w : ℕ → State) : Prop := ∀ k, IsStep (w k) (w (k + 1))

theorem exists_periodic_isADMMSeq :
    ∃ w : ℕ → State, IsADMMSeq w ∧ Nonneg (w 0).2.2.1 ∧ (∀ k, w (k + 66) = w k) ∧
      (∀ i < 66, ∀ j < 66, w i = w j → i = j) ∧ ∀ k, ¬ IsStep (w k) (w k)

theorem not_forall_isADMMSeq_tendsto :
    ¬ ∀ w : ℕ → State, IsADMMSeq w → ∃ l : State, Filter.Tendsto w Filter.atTop (nhds l)
```

A sweep is defined by its three minimisations, as in the paper's (1.5), and not by closed-form updates. Five more theorems show that the problem is of the kind the paper describes: `F_pos` and `G_pos` (Q₁ and Q₂ are positive definite), `exists_solution` (the problem has a solution), and `exists_isStep` and `isStep_unique` (every state has exactly one next state). A fixed point of the sweep is a state `w` with `IsStep w w`; the solution is one (`isStep_kkt`), and the periodic sequence never visits one.

### The second problem: an attracting cycle (new in v1.1.0)

The second problem is `minimise ½ xᵀQₓx + c₁ᵀx + ½ yᵀQᵧy + c₂ᵀy subject to A x + B y + z = b, z ≥ 0` with `x, y, z` in ℝ³ and the rational data of the paper's (4.1). Its definitions are in the namespace `ThreeBlockADMM.Attract`, with `IsStep` and `IsADMMSeq` defined in the same way.

```lean
theorem Attract.exists_open_not_tendsto :
    ∃ U : Set State, IsOpen U ∧ (∃ w ∈ U, 0 < w.2.2.1.1 ∧ 0 < w.2.2.1.2.1 ∧ 0 < w.2.2.1.2.2) ∧
      ∀ w : ℕ → State, IsADMMSeq w → w 0 ∈ U →
        ¬ ∃ l : State, Filter.Tendsto w Filter.atTop (nhds l)

theorem Attract.exists_attracting_cycle :
    ∃ (U : Set State) (p : ℕ → State), IsOpen U ∧
      (∃ w ∈ U, 0 < w.2.2.1.1 ∧ 0 < w.2.2.1.2.1 ∧ 0 < w.2.2.1.2.2) ∧
      IsADMMSeq p ∧ (∀ k, p (k + 23) = p k) ∧ (∀ i < 23, ∀ j < 23, p i = p j → i = j) ∧
      ∀ w : ℕ → State, IsADMMSeq w → w 0 ∈ U →
        ∀ j : ℕ, Filter.Tendsto (fun n : ℕ => w (23 * n + j + 2)) Filter.atTop (nhds (p (j + 1)))
```

In words: there is an open set `U` of states `(x, y, z, λ)` in ℝ¹², containing states with `z > 0`, such that no ADMM sequence started in `U` converges; each of them converges, phase by phase, to one ADMM sequence of minimal period 23. Six more theorems (`Qx_pos`, `Qy_pos`, `exists_solution`, `exists_isStep`, `isStep_unique`, `exists_periodic_isADMMSeq`) play the same role as for the first problem.

**With three identity blocks.** In the variables `u = A x` and `w = B y` the same problem reads `minimise F(A⁻¹u) + G(B⁻¹w) subject to u + w + z = b, z ≥ 0`, with every constraint block the identity. `FI`, `GI`, `IsStepI` and `IsADMMSeqI` are its objective blocks, sweep and sequences, and the eight theorems hold for it under the names `exists_open_not_tendstoI`, `exists_attracting_cycleI`, and so on (the paper's Corollary 4.2).

## What is new, and what is not

- **The counterexamples are Xu and Wang's.** The paper says the first was constructed with Codex and GPT-5.6 Sol and the second with Kimi Code and Kimi K3, and that both were checked in exact rational arithmetic by Python programs that accompany it.
- **This is a formal proof of both.** The paper says its certificates "have not yet been fully translated into formal proofs inside a proof assistant" and names Lean as a natural next step. As far as we can find, these are the first formal proofs of either result.
- **The method is stated through its minimisations.** The closed forms (2.2) of the three steps are proved from that definition, including that each minimiser is unique. Nothing about ADMM is assumed.
- **The periodic point is recomputed.** `gen/consts.py` builds the data from the paper's formulas (2.3) to (2.5) and solves for the fixed point of the 66-sweep map; nothing is copied from the authors' certificate files, and the result was not compared with them. The Lean kernel then runs the 66 sweeps, so the generator is not trusted.
- **The remaining claims of Theorem 2.1 are proved as well:** the sign word (00)²(01)⁶⁴ of the projections and the margin of more than 1/1000 (`orbit_signs`). Boundedness follows from periodicity and is not stated separately.
- **Proposition 4.1 is proved in full for the second problem** (v1.1.0): the cycle of period 23, an open set of starting states, and convergence to the cycle from every one of them. The paper states the attraction for *reduced* initial states `(y, z + λ)` in an ellipsoid; here the open set is a set of full states `(x, y, z, λ)`, namely those whose first sweep lands in that ellipsoid, and it is shown to contain states with `z > 0`. The periodic point, the factorisation of the paper's matrix `P` and the certificate of contraction were recomputed; the matrix `P` and the radius 1/4000 of the ellipsoid are the paper's.
- **Corollary 4.2 is proved as well:** the change of variables `(x, y, z, λ) ↦ (A x, B y, z, λ)` maps sweeps to sweeps and is a homeomorphism, so the open set and the convergence carry over to the problem with three identity blocks.
- **Not included:** uniqueness of the KKT points; Section 3 (multiplier relaxation); Corollary A.1 (persistence under perturbation of the data).
- **Scope of the conclusions.** For the first problem the theorems concern one starting point. For the second they concern the open set `U`; they say nothing about starting points outside it, and nothing about other penalty parameters or other orders of the blocks.

## How the proof works

1. **Closed forms** (`ThreeBlockADMM/Quadratic.lean`, `Step.lean`). For a positive definite 2×2 form, completing the square shows that a point minimises the form plus a linear term exactly when it solves the linear system (`quad_min_iff`). This gives the x- and y-steps, with `M = (Q₁ + I)⁻¹` and `N = (Q₂ + I)⁻¹`. The z-step is a minimisation over the non-negative quadrant; it separates into two coordinates, each a projection onto `[0, ∞)` (`proj_min_iff`). So a sweep is a function of the state: `isStep_iff : IsStep w w' ↔ w' = stepR w`.
2. **From ℝ to ℚ** (`stepR_cast`). The same function over the rationals, `stepQ`, can be evaluated by the kernel, and the real sweep of a rational state is the rational sweep.
3. **The cycle** (`ThreeBlockADMM/Orbit.lean`, generated). The starting state `w0` has rational coordinates with numerators of about 1,140 digits. The kernel checks `stepQ^[66] w0 = w0` and that the 66 states on the way are distinct, in exact arithmetic (`decide +kernel`).
4. **Non-convergence** (`ThreeBlockADMM/Main.lean`). The subsequences at indices `66 n` and `66 n + 1` are constant with different values, so the sequence has no limit. If a state of the sequence were a fixed point, the sequence would be constant from there on.
5. **The solution** (`kkt_optimal`). The objective at a feasible point minus its value at the KKT point is a sum of two positive semidefinite forms and `z₁ ≥ 0`.
6. **The data** (`ThreeBlockADMM/Paper.lean`). The numbers in the definitions are the ones the paper's formulas produce: `M` and `N` from (2.3) and (2.4), `Q₁ = M⁻¹ − I`, `Q₂ = N⁻¹ − I`, the KKT point and `b̄` from (2.5), and the spectra of (2.6).

### The second problem: following a neighbourhood of the cycle

1. **Closed forms** (`ThreeBlockADMM/Attract/Step.lean`). As before, with `Kₓ = (Qₓ + AᵀA)⁻¹` and `Kᵧ = (Qᵧ + BᵀB)⁻¹`. The linear part of a sweep is written once, for any rational vector space, so that the same code acts on real vectors, on rational vectors and on affine forms.
2. **Reduced states.** After the first sweep, `z` and `λ` are the positive and negative parts of `t = z + λ`, so a state is determined by `(y, t)` in ℝ⁶.
3. **Affine forms** (`Forms.lean`). A reduced state near the cycle is the cycle's state plus a perturbation `e`. Each coordinate is an affine form in `e` with rational coefficients, and as long as the signs of the three coordinates of `t` are known, a sweep maps affine forms to affine forms by a rational computation, which the kernel runs.
4. **Sign margins.** On the ellipsoid `eᵀPe < 1/4000`, an affine form `c + a·e` keeps the sign of `c` when `(a P⁻¹ aᵀ)/4000 < c²`, by the Cauchy–Schwarz inequality for `P`. The kernel checks this for the 69 projections of one period, along the paper's sign word (4.2).
5. **Return and contraction** (`Lyapunov.lean`, `Dominance.lean`, `Contract.lean`). After 23 sweeps the affine forms have the constants they started with, so the period maps `s0 + e` to `s0 + M e`. The kernel checks that `(9/10) TᵀPT − (MT)ᵀP(MT)` is diagonally dominant for a small rational matrix `T`, which gives `(M e)ᵀP(M e) ≤ (9/10) eᵀPe`: the ellipsoid is invariant and the perturbation tends to 0.
6. **Non-convergence** (`Attract/Main.lean`). In the ellipsoid, the first coordinate of `z` is at least 1/20 at the start of each period and 0 five sweeps later, so the sequence has no limit. The open set `U` is the preimage of the ellipsoid under the first sweep, which is continuous.
7. **Three identity blocks** (`Attract/Identity.lean`). `A` and `B` are invertible, with explicit rational inverses, and the augmented Lagrangian of the transformed problem at `(A x, B y, z, λ)` is that of the original problem at `(x, y, z, λ)`. So the sweeps correspond, and every theorem transfers.

The numbers of this part have about 1,900 digits. All of its kernel checks together take about 11 seconds.

### Sanity checks

- The kernel also confirms that `stepQ^[33] w0 ≠ w0` and `stepQ^[65] w0 ≠ w0`, that the state obtained from `w0` by adding 1 to one coordinate of `z` does not return to itself after 66 sweeps, and that the wrong sign word is rejected.
- The KKT point is a fixed point of `stepQ` and is not among the 66 states.
- Before each formalization, a separate Python program in exact rational arithmetic reproduced the cycle from the paper's formulas; for the second problem it also reproduced the paper's sign margins, the leading minors of `P` and the Lyapunov inequality.
- For the second problem the kernel also confirms that the margin check fails for the reversed sign word and for a word with a wrong first pattern, that the affine forms do not return after 22 sweeps, that the contraction check fails for the identity matrix, and that the KKT point and a state with 1/100 added to `z` (in place of 1/1000) are not in the open set.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions and the 23 theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `ThreeBlockADMM/Defs.lean` | The definitions of all three problems: the augmented Lagrangians, `IsStep`, `IsADMMSeq` and their counterparts, in the order of `Challenge.lean` |
| `ThreeBlockADMM/Quadratic.lean` | Minimisers of a positive definite quadratic in two variables, and the projection onto `[0, ∞)` |
| `ThreeBlockADMM/Step.lean` | The closed form of a sweep, over ℝ and over ℚ |
| `ThreeBlockADMM/Orbit.lean` | Generated: the periodic point and the kernel checks |
| `ThreeBlockADMM/Paper.lean` | The data against the paper's formulas; the sign word and the margin |
| `ThreeBlockADMM/Main.lean` | The seven theorems for the first problem |
| `ThreeBlockADMM/Attract/Quadratic.lean`, `Step.lean` | Positive definite forms in three variables; the closed form of a sweep, over ℝ, over ℚ and over any rational vector space |
| `ThreeBlockADMM/Attract/Forms.lean` | Affine forms, the sweep on them, the ellipsoid, the sign margins |
| `ThreeBlockADMM/Attract/Lyapunov.lean`, `Contract.lean`, `Cycle.lean` | Quadratic forms of rational matrices, the contraction check, one period and all periods |
| `ThreeBlockADMM/Attract/Consts.lean`, `Dominance.lean`, `Orbit.lean` | Generated: the inverse matrices, the diagonal dominance lemma, the periodic point and the kernel checks |
| `ThreeBlockADMM/Attract/Main.lean` | The eight theorems for the second problem |
| `ThreeBlockADMM/Attract/Identity.lean` | The change of variables to three identity blocks, and the same eight theorems for that problem |
| `gen/consts.py`, `gen/emit.py` | The generator of `Orbit.lean` |
| `gen/consts23.py`, `gen/emit23.py` | The generator of the three generated modules of `Attract` |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

On an Apple M4 the project's own modules build in about a minute; the two generated modules with the kernel checks take about 4 and 11 seconds.

`lake comparator` replays the proof through Lean's kernel and through the toolchain's two independent kernels, NanoDa and con-ron. The Palomar registry requires Lean's kernel and NanoDa and treats con-ron as optional. This repository's CI does the same: one job requires Lean's kernel and NanoDa, and a second job gives con-ron 45 minutes and reports the outcome without failing the run if the time runs out. con-ron is slow on greatest common divisors of large numbers, and the kernel checks of the second problem reduce fractions of about 1,900 digits at every step, so it is not expected to finish. To run one kernel at a time:

```sh
./scripts/verify-comparator.sh --kernels nanoda
./scripts/verify-comparator.sh --kernels con-ron
```

To regenerate the generated modules:

```sh
python3 gen/emit.py ThreeBlockADMM
python3 gen/emit23.py ThreeBlockADMM/Attract
```

## How to cite

Goldstick, D. I. (2026). *Lean 4 Verification of Xu and Wang's Counterexample to the Convergence of Three-Block ADMM with an Identity Third Block*. Zenodo. https://doi.org/10.5281/zenodo.24642193 (all versions; v1.1.0 is https://doi.org/10.5281/zenodo.24658161, and v1.0.0, with the first problem only, is https://doi.org/10.5281/zenodo.24642194). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Counterexamples:** Kenan Xu and Xiangfeng Wang (arXiv:2608.14396, CC BY 4.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the model Claude Fable 5.2, under the direction of David I. Goldstick, who is responsible for this work.

## References

- K. Xu and X. Wang, *AI-Assisted Discovery and Construction of a Counterexample to the Convergence of Three-Block ADMM with the Identity Matrix as Its Third Constraint Block*, arXiv:2608.14396 (2026). https://arxiv.org/abs/2608.14396
- C. Chen, B. He, Y. Ye and X. Yuan, *The direct extension of ADMM for multi-block convex minimization problems is not necessarily convergent*, Math. Program. 155 (2016), no. 1–2, 57–79.
- S. Boyd, N. Parikh, E. Chu, B. Peleato and J. Eckstein, *Distributed optimization and statistical learning via the alternating direction method of multipliers*, Found. Trends Mach. Learn. 3 (2011), no. 1, 1–122.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
