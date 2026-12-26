# Fixed-market realization handoff

The reference is the exact-settlement note in `Undecidable-Econ` at revision `ecb7431`,
`research/signature-results/RESULTS.md`, especially Sections 2–5. This project is a separate
local Lean checkout. It does not change the research-note repository.

## Verified components

| Source | Lean file | Main coverage |
| --- | --- | --- |
| §1.1 | `ExactSettlement/Exchange.lean` | Real budget maximization, marginal demands at positive prices, finite common-denominator settlement |
| §2 | `ExactSettlement/ThreeTrader.lean` | Equilibrium classification and strict welfare signs, rational-square discriminant, explicit settlements and dense gift sets |
| §3 | `ExactSettlement/BoundedEquation.lean` | A fixed bounded polynomial for arbitrary rational input polynomials. Positive rational gifts admit rational zeros exactly when the input polynomial has a rational witness. Real zeros exist and are uniformly bounded. All coordinates vanish at gift zero. |
| §4, steps 1–2 | `ExactSettlement/Realization.lean`, `ExactSettlement/Simplex.lean` | Positive integer top-up, signed excess identity, vertex price chart and multiplier conditions |
| §4, steps 3–4 | `ExactSettlement/Gates.lean`, `ExactSettlement/Assembly.lean` | Local affine, multiplication and policy equations, signed level adjustments, constant correction household, one-commodity transfer form |
| §4, steps 5–6 | `ExactSettlement/Boundary.lean`, `ExactSettlement/Assembly.lean` | Uniform upper-face exclusion and exact chart characterization under specified auxiliary-instruction hypotheses |
| §4, step 7 | `ExactSettlement/Units.lean` | Equilibrium and existence of a common lot size are invariant under nonzero positive rational changes of commodity units |

`exists_chart_characterization` identifies the remaining mathematical interface. It assumes
a continuous auxiliary excess function, a uniform upper-face bound, correct evaluation
at zero multiplier, and explicit interior evaluations. The theorem proves the equivalence
to the ordinary state or a zero of the encoded equation. The generic price-chart lemmas
separately connect a realized household system to excess demands.

## Remaining proof work

1. Compile a supplied multivariate polynomial into a finite sequence of affine and product
   instructions with rational coefficients. Give each stored coordinate an explicit positive
   shift on the primary box. Use the local bounds and exactness in `Gates.lean` to prove
   the instruction hypotheses in `exists_chart_characterization` by induction. Extend
   denominators continuously outside the feasible chart using the same lower cutoff as
   `chartPrimaryExcess`.
2. Construct the individual household affine forms for those instructions and the policy
   pair. Use `excessForm_add_constant_recipe` to remove the aggregate fixed linear parts.
   Use the integer top-up and `physical_coordinateTransfer_scaled` to show that endowments
   are positive and that only the two transfer parties trade the one physical endowment
   good as the gift varies. Apply `isEquilibrium_changeUnits_iff` when normalizing the
   rescaled prices.
3. Verify the donor and recipient changes in recipe levels and add the opposite-sign
   recipe-one trader pairs to recover primary coordinates from consumption. Prove both
   directions of the equivalence between exactly settleable reversals and rational
   witnesses for the original polynomial. This proof must allow real supporting prices.
4. Decide separately whether to formalize the optional binary-settlement and smooth-utility
   versions. The arbitrary enumerable-set formulation also needs the external arithmetic
   theorem as a separately identified premise or formal dependency.

The arbitrary-polynomial **economy** and its welfare-and-settlement equivalence remain open
in Lean. The bounded-polynomial theorem alone is an algebraic encoding and has no
equilibrium conclusion.
