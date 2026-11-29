# Three-block ADMM with an identity third block can fail to converge, in Lean 4

A machine-checked Lean 4 proof of Theorem 2.1 of Kenan Xu and Xiangfeng Wang, [*AI-Assisted Discovery and Construction of a Counterexample to the Convergence of Three-Block ADMM with the Identity Matrix as Its Third Constraint Block*](https://arxiv.org/abs/2608.14396) (arXiv:2608.14396, 2026).

The alternating direction method of multipliers (ADMM) converges for two blocks of variables. Its direct extension to three blocks can diverge (Chen, He, Ye and Yuan, 2016), but, as Xu and Wang note, the examples of that paper do not have the identity as the third block of the constraint. That case arises whenever an inequality constraint is rewritten with a slack variable, and Xu and Wang say it was unresolved. Xu and Wang give a quadratic program

> minimise ½ xᵀQ₁x + ½ yᵀQ₂y subject to x + y + z = b̄, z ≥ 0,

with x, y, z in ℝ², positive definite Q₁ and Q₂, and rational data, on which the method with penalty parameter 1 has a periodic sequence of minimal period 66 that never reaches the solution. So the method can fail to converge even when the first two objective blocks are strongly convex quadratics and every block of the constraint is the identity.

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

## What is new, and what is not

- **The counterexample is Xu and Wang's.** The paper says it was constructed with Codex and GPT-5.6 Sol, and checked in exact rational arithmetic by Python programs that accompany it.
- **This is a formal proof of it.** The paper says its certificates "have not yet been fully translated into formal proofs inside a proof assistant" and names Lean as a natural next step. As far as we can find, this is the first formal proof of the result.
- **The method is stated through its minimisations.** The closed forms (2.2) of the three steps are proved from that definition, including that each minimiser is unique. Nothing about ADMM is assumed.
- **The periodic point is recomputed.** `gen/consts.py` builds the data from the paper's formulas (2.3) to (2.5) and solves for the fixed point of the 66-sweep map; nothing is copied from the authors' certificate files, and the result was not compared with them. The Lean kernel then runs the 66 sweeps, so the generator is not trusted.
- **The remaining claims of Theorem 2.1 are proved as well:** the sign word (00)²(01)⁶⁴ of the projections and the margin of more than 1/1000 (`orbit_signs`). Boundedness follows from periodicity and is not stated separately.
- **Not included:** uniqueness of the KKT point; Section 3 (multiplier relaxation); Section 4 (a second instance whose cycle of period 23 attracts nearby starting points); Corollary A.1 (persistence under perturbation of the data).
- **Scope of the conclusion.** The theorems concern one problem and one starting point. They say nothing about how the method behaves from other starting points on this problem.

## How the proof works

1. **Closed forms** (`ThreeBlockADMM/Quadratic.lean`, `Step.lean`). For a positive definite 2×2 form, completing the square shows that a point minimises the form plus a linear term exactly when it solves the linear system (`quad_min_iff`). This gives the x- and y-steps, with `M = (Q₁ + I)⁻¹` and `N = (Q₂ + I)⁻¹`. The z-step is a minimisation over the non-negative quadrant; it separates into two coordinates, each a projection onto `[0, ∞)` (`proj_min_iff`). So a sweep is a function of the state: `isStep_iff : IsStep w w' ↔ w' = stepR w`.
2. **From ℝ to ℚ** (`stepR_cast`). The same function over the rationals, `stepQ`, can be evaluated by the kernel, and the real sweep of a rational state is the rational sweep.
3. **The cycle** (`ThreeBlockADMM/Orbit.lean`, generated). The starting state `w0` has rational coordinates with numerators of about 1,140 digits. The kernel checks `stepQ^[66] w0 = w0` and that the 66 states on the way are distinct, in exact arithmetic (`decide +kernel`).
4. **Non-convergence** (`ThreeBlockADMM/Main.lean`). The subsequences at indices `66 n` and `66 n + 1` are constant with different values, so the sequence has no limit. If a state of the sequence were a fixed point, the sequence would be constant from there on.
5. **The solution** (`kkt_optimal`). The objective at a feasible point minus its value at the KKT point is a sum of two positive semidefinite forms and `z₁ ≥ 0`.
6. **The data** (`ThreeBlockADMM/Paper.lean`). The numbers in the definitions are the ones the paper's formulas produce: `M` and `N` from (2.3) and (2.4), `Q₁ = M⁻¹ − I`, `Q₂ = N⁻¹ − I`, the KKT point and `b̄` from (2.5), and the spectra of (2.6).

### Sanity checks

- The kernel also confirms that `stepQ^[33] w0 ≠ w0` and `stepQ^[65] w0 ≠ w0`, that the state obtained from `w0` by adding 1 to one coordinate of `z` does not return to itself after 66 sweeps, and that the wrong sign word is rejected.
- The KKT point is a fixed point of `stepQ` and is not among the 66 states.
- Before the formalization, a separate Python program in exact rational arithmetic reproduced the cycle from the paper's formulas.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: the definitions and the seven theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `ThreeBlockADMM/Defs.lean` | The problem, the augmented Lagrangian, `IsStep`, `IsADMMSeq` |
| `ThreeBlockADMM/Quadratic.lean` | Minimisers of a positive definite quadratic in two variables, and the projection onto `[0, ∞)` |
| `ThreeBlockADMM/Step.lean` | The closed form of a sweep, over ℝ and over ℚ |
| `ThreeBlockADMM/Orbit.lean` | Generated: the periodic point and the kernel checks |
| `ThreeBlockADMM/Paper.lean` | The data against the paper's formulas; the sign word and the margin |
| `ThreeBlockADMM/Main.lean` | The seven theorems |
| `gen/consts.py`, `gen/emit.py` | The generator of `Orbit.lean` |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires.

```sh
lake exe cache get               # fetch prebuilt Mathlib
lake build
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

On an Apple M4 the project's own modules build in about 25 seconds; the generated module takes about 4 seconds and 3.5 GB of memory.

To regenerate the generated module:

```sh
python3 gen/emit.py ThreeBlockADMM
```

## How to cite

Goldstick, D. I. (2026). *Lean 4 Verification of Xu and Wang's Counterexample to the Convergence of Three-Block ADMM with an Identity Third Block*. Zenodo. https://doi.org/10.5281/zenodo.24642193 (all versions; v1.0.0 is https://doi.org/10.5281/zenodo.24642194). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Counterexample:** Kenan Xu and Xiangfeng Wang (arXiv:2608.14396, CC BY 4.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization was produced with Claude (Anthropic) in Claude Code, using the model Claude Fable 5.2, under the direction of David I. Goldstick, who is responsible for this work.

## References

- K. Xu and X. Wang, *AI-Assisted Discovery and Construction of a Counterexample to the Convergence of Three-Block ADMM with the Identity Matrix as Its Third Constraint Block*, arXiv:2608.14396 (2026). https://arxiv.org/abs/2608.14396
- C. Chen, B. He, Y. Ye and X. Yuan, *The direct extension of ADMM for multi-block convex minimization problems is not necessarily convergent*, Math. Program. 155 (2016), no. 1–2, 57–79.
- S. Boyd, N. Parikh, E. Chu, B. Peleato and J. Eckstein, *Distributed optimization and statistical learning via the alternating direction method of multipliers*, Found. Trends Mach. Learn. 3 (2011), no. 1, 1–122.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
