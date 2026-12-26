# Proof outline

Fix a rational polynomial $P(t,r)$, where $t$ is the gift and $r$ consists of finitely
many witness variables. The market depends on $P$ and is fixed before $t$ varies.

**Bounded polynomial system.** Homogenize the witness variables, leaving the gift as a
separate input. Put the new witness coordinates on a sphere of radius $t$. A sum of squares
enforces this sphere and a distinguished coordinate $b=t$. Its final constraint has the
form $H^2=2M^2 z^2$. Every sphere direction extends to a real solution. Rational solutions
require $H=0$, and the irrationality of $\sqrt{2}$ ensures that the rational homogeneous
scale is nonzero at positive gifts. Conversely, a rational witness can be scaled to fit
strictly inside the sphere, with the leftover squared radius filled by four rational
squares. One constant $M$ bounds all the coordinates on the policy interval.

**Market construction.** Use the vertices of a weighted simplex as commodities, so normalized
prices are its barycentric coordinates. A household has an affine recipe and a signed
affine endowment. Evaluating these at the vertices gives physical quantities. An integer
top-up by the household's own recipe makes its endowment positive throughout the policy
interval. The top-up cancels from its excess demand. Its optimal recipe level is income
divided by recipe cost. With nonnegative prices, an equilibrium exists exactly when the sum
of minimum demands does not exceed supply on any good. Walras' law makes any surplus free.

**Arithmetic instructions and the gift.** An affine instruction uses one fraction and a
fixed correction. A multiplication instruction uses three fractions to compute a product
of stored positive values. Positive shifts make these operations work for signed
intermediate values. The Lean compiler constructs a finite circuit for any rational
polynomial and proves bounds on every register even at boundary candidates. A single
constant-recipe household cancels the fixed aggregate linear terms. Two households move
opposite amounts of one good. A fixed rational change of units makes this precisely a gift
of $t$ physical units and preserves equilibrium and the existence of a common lot size.

**Boundary and welfare.** For small positive auxiliary weights a compactness argument rules
out full use of the simplex capacity. At any limiting full-capacity point the auxiliary
multiplier is zero, so all instructions evaluate correctly. Some active primary coordinate
then has strictly negative excess, contradicting its nonnegative multiplier. At slack
capacity the primary conditions give exactly the ordinary branch with every shifted
primary coordinate equal to five, or the zero set of the bounded polynomial. Both have
positive prices. In recipe levels the donor moves by $2b-t$ and the recipient by
$(t-2b)/4$. The benchmark is unique because the bounded branch has only the zero point
at $t=0$.

**Settlement.** A rational witness gives rational coordinates, hence rational supporting
prices and consumption. Finitely many rational net trades have a common denominator.
Conversely, at a rational gift, exact settlement implies rational consumption. A
constant-recipe household for each primary coordinate recovers that coordinate from
its consumption of the reference good, including when the hypothesis allows arbitrary
real supporting prices. A reversal therefore gives a rational bounded-system solution
and hence a rational witness for the input polynomial.
