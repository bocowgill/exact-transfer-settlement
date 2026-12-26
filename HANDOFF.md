# Proof map

The source is the exact-settlement note in `Undecidable-Econ` at revision `ecb7431`,
`research/signature-results/RESULTS.md`, Sections 2–5. This separate Lean project
records the arbitrary-polynomial Leontief result as
`ExactSettlement.arbitrary_polynomial_fixed_market`.

| Lean files | Coverage |
| --- | --- |
| `Exchange.lean`, `Bilateral.lean` | Affordability, clearing, real deviations, exact lot settlement and the fixed-market specification |
| `BoundedEquation.lean`, `Encoding.lean` | The bounded real branch and its rational-witness equivalence, with uniform bounds on the policy interval |
| `Realization.lean`, `Simplex.lean`, `PriceChart.lean` | Minimum demands, positive integer top-ups, affine price coordinates, vertex inequalities and price inversion |
| `Instructions.lean`, `Gates.lean`, `Circuit.lean`, `Compiler.lean` | Composition of affine and product instructions, the proof that they implement any rational polynomial, and uniform bounds at nonzero multipliers |
| `Boundary.lean`, `Assembly.lean`, `Policy.lean` | Uniform upper-face exclusion and the two-branch equilibrium characterization |
| `Households.lean`, `Market.lean`, `Scaled.lean`, `Units.lean`, `Normalized.lean` | Household recipes, the correction household and the fixed transfers of a single physical good |
| `Observables.lean`, `FixedMarket.lean` | The parties' welfare changes, recovering primary coordinates from actual consumption, and exact settlement in the same fixed market |
| `ThreeTrader.lean` | The separate three-trader example and its rational-square criterion |

The statement of record is in `Challenge.lean`, which imports Mathlib only. The excerpt
reproduces the economic data and predicates from the substantive modules. Comparator
compares the theorem in `Challenge` to the proof exported by `Solution`.
