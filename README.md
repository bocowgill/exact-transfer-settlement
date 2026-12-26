# Exact settlement of the transfer paradox in a fixed exchange economy

**Author:** Bo Cowgill

Bo Cowgill reviewed and approved the formalization package.

A gift can benefit the donor and hurt the recipient at competitive equilibrium. This
project asks when that reversal can be delivered exactly if everyone must trade in
whole numbers of lots with one common lot size.

For any rational multivariate polynomial $P(t,r)$, the proof constructs one finite
Leontief exchange economy with rational recipes and initial endowments. The identities
of the two transfer parties and the good they transfer are fixed. Only the gift amount
$t$ varies. The no-gift equilibrium is unique. At each $0<t\le 1$, both
$(t,-t/4)$ and $(-t,t/4)$ occur as the donor's and recipient's utility changes,
and those are the only possible pairs. At a rational gift $t$ in that interval, the
first outcome is exactly settleable at a competitive equilibrium if and only if
$P(t,r)=0$ for some rational $r$. An exact settlement uses one positive integer
denominator for all net trades. Households optimize over real affordable bundles,
and equilibrium prices in the settlement test may be arbitrary real prices.

[Challenge statement](Challenge.lean) · [Lean proof](ExactSettlement/FixedMarket.lean) ·
[Mathematical proof outline](PROOF.md)

## Source and scope

The formalization follows Sections 3–5 of the exact-settlement research note,
*Can a transfer hurt its recipient in a market that settles in finite lots?*
Codex assisted with the Lean formalization. The compared result is the
arbitrary-polynomial Leontief theorem. Sections of the research note on binary
lots and alternative utility classes are outside that result.
The arbitrary-enumerable-set formulation additionally uses a Diophantine
representation theorem. [Arithmetic source](https://arxiv.org/abs/2611.16130v2)

The project also contains the three-trader example calibrated from Kamei. A gift of 10
cannot be settled exactly at its real equilibrium. A gift of 14 settles in whole units.
Both gifts produce the reversal. [Example](ExactSettlement/ThreeTrader.lean) ·
[Kamei's paper](https://ideas.repec.org/p/pra/mprapa/111307.html)

## Replay

The project pins Lean 4.36.0 and Mathlib. In a fresh checkout run:

```sh
lake exe cache get
lake --wfail build ExactSettlement Challenge Solution
```

On Linux with Bubblewrap, run `python3 scripts/verify-comparator.py`. Comparator checks the
Solution with Lean, con-ron and NanoDa. The trusted local macOS command is
`python3 scripts/verify-comparator.py --local`, which disables Comparator sandboxing.
