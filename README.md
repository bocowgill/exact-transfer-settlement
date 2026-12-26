# Exact delivery and the transfer paradox

This Lean 4 project formalizes the three-trader example in the exact-settlement note and
develops the arbitrary-polynomial market construction. Households maximize Leontief utility
against all affordable nonnegative real bundles. Exact settlement means there is one
positive integer N such that every net trade is a multiple of 1/N.

## Three-trader result

For every gift in [0,20), Lean verifies existence and uniqueness of the normalized real
equilibrium. Every positive gift in that range makes the donor better off and the recipient
worse off relative to the no-gift equilibrium. For rational gifts, an exact settlement
exists exactly when the discriminant of the clearing equation is a rational square.

- Gift 10 has a real equilibrium, with iron price ratio (5 + √65)/20. No equilibrium
  allocation at that gift can settle at any common lot size.
- Gift 14 has the integer equilibrium allocation ((48,96), (56,56), (16,48)). It settles
  in whole units.
- Every open subinterval of (0,20) contains a rational gift of each kind.

The economy's endowment and utility calibration is adapted from Kenju Kamei's
*Transfer paradox in a general equilibrium economy: An experimental investigation*,
Table 1 and Appendix I. The exact-settlement analysis follows the research note.
[Source calibration](https://ideas.repec.org/p/pra/mprapa/111307.html)

## General construction

Lean verifies the rational-witness equivalence for the bounded polynomial and the real
existence and uniform bounds. It also verifies the reduction from competitive equilibrium
to an affine price chart, the coordinate conditions for the local instructions, and the
compactness step excluding the upper simplex face. The chart characterization takes
precise hypotheses on the compiled instructions. Constructing and verifying those
instructions as one finite exchange economy for every input polynomial is still in progress.

[Source map and handoff](HANDOFF.md)

## Build

The project pins Lean 4.36.0 and Mathlib. With the matching dependencies cached, run
`lake --wfail build ExactSettlement`. For a fresh checkout, fetch the Mathlib cache first
with `lake exe cache get`.
