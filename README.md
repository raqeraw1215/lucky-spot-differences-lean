# Higher differences and dependence for lucky parking spots

[Paper (PDF)](paper/main.pdf) · [Main theorem](Lucky.lean#L25) · [Reflected pairs](Lucky/Mirror/Result.lean#L76) · [Proof map](THEOREMS.md) · [Verification log](logs/verification.txt) · [Prior work](PRIOR_ART.md)

A car takes the first vacant spot at or to the right of its preference. Choose
uniformly among the preference words of length $n$ for which all cars park.
Spot $j$ is **lucky** if its occupant requested $j$. Write $L_j$ for this event
and $p_n(j)$ for its probability. The index $j$ specifies a position on the
street, independently of the occupant's arrival rank.

## Results

Keep $j$ fixed and change the length $n$. Set

$$
D_j(n)=\frac{j+1}{2j}-p_n(j),\qquad
\Delta f(n)=f(n+1)-f(n).
$$

For every $2\le j\le n$ the deficit is positive. For every integer $h\ge1$
and every real $s>0$,

$$
(-1)^h\Delta^h\log D_j(n)>0,\qquad
(-1)^h\Delta^h(D_j^s)(n)>0.
$$

This includes $j=2$, $n=j$, and $s=1$. The proof gives a real extension
with the same signs for successive differences with arbitrary positive steps.

For $1\le m<n$, condition on a lucky tail $B_{m,n}=L_{m+1}\cap\cdots\cap L_n$.
This event has positive probability. Deleting every request above $m$ leaves
a uniform length-$m$ parking word. For $2\le j\le m<n$,

$$
\Pr_n(L_j\mid B_{m,n})=p_m(j)<p_n(j).
$$

Thus the indicator at $j$ has strictly negative covariance with the tail
indicator, in particular with the last spot's indicator when $m=n-1$.
The first spot is always lucky and has zero covariance.

For example, $6$ of the $9$ successful three-car words with a lucky last spot
also have a lucky second spot. Without conditioning, the second spot is lucky
in $11$ of $16$ words. The covariance is $-3/256$.

### An interior pair

For **reflected spots** $2\le i<j$ with $i+j=n+1$, the two indicators have
strictly negative covariance. Write $z_k=(k+1)^{k-1}/k!$ for $k\ge1$ and $z_0=1$.
Theorem 8 gives the quantitative bound

$$
\operatorname{Cov}(\mathbf 1_{L_i},\mathbf 1_{L_j})
\le -\frac{z_{j-1}z_{n-j}}{z_n}\bigl(p_n(i)-p_{j-1}(i)\bigr)<0.
$$

For instance, at $n=4$ the covariance of spots 2 and 3 is $-188/15625$
and the upper bound is $-132/15625$.

## How the proof works

The [one-spot count](vendor/romman/README.md) gives a polynomial in $x=n+1$
with degree at most $j-2$. Its values at $1,\ldots,j-1$ alternate in sign,
forcing one simple zero in each intervening interval. In the negative
logarithmic derivative, each zero pairs with a unit interval. Subtracting the
left-endpoint reciprocal leaves a positive function whose negative derivative
is $1/((y-1)y^2)$. Products, sums and subtraction of positive translates give
the sign theorem. Equal insertion multiplicities give the conditional identity.

For reflected pairs, give each spot separate weights for lucky and unlucky
outcomes. A recursion at the last occupied spot leads to a decomposition
into consecutive blocks. Cutting through the middle gives a positive
semidefinite quadratic form. Reflecting a centered mark turns its diagonal
inequality into the displayed covariance bound.

The development uses ordered preference lists and the greedy rule all the
way through. The [finite uniform model](Lucky/Model.lean) and
[conditional law](Lucky/Conditioning.lean) contain the definitions of probability,
conditional probability, expectation, indicators and covariance.

## Reproduce

Use Git, [Lean with Lake](https://lean-lang.org/install/) and Python 3.10 or
later. The project pins Lean 4.33.1 and Mathlib
[`0df444a360ea`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
From a fresh clone, run

```sh
git clone https://github.com/raqeraw1215/lucky-spot-differences-lean.git
cd lucky-spot-differences-lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The default target imports the whole proof. [Audit.lean](Audit.lean) prints the
axioms of 57 declarations. The recorded clean build uses only `propext`,
`Classical.choice` and `Quot.sound`. For an automated build, dependency check
and Lean kernel replay of all 36 project and vendored modules, run

```sh
python checks/verify.py --replay
```

The replay uses the Lean distribution's `leanchecker`. It rechecks the
compiled declarations relative to each module's imports. The scripts below use
only the standard library. The last script compares the licensed extract
against its pinned GitHub source and needs network access.

```sh
python checks/exact.py
python checks/pairs.py
python checks/reflection.py
python checks/upstream.py
```

The paper has no external bibliography or graphics. To regenerate it with
[Tectonic](https://tectonic-typesetting.github.io/), run `tectonic paper/main.tex`
from the repository root. Sources, scope and checks are described in
[the declaration map](THEOREMS.md), [audit notes](VERIFICATION.md) and
[the prior-work search](PRIOR_ART.md).

## Scope and attribution

The single-spot enumeration, the polynomial-form conjecture and the basic
last-request deletion observation have predecessors. This work focuses on
all orders in the length variable, their real extension and the resulting
conditional strict inequality. It also proves the reflected-pair theorem via a
weighted enumeration. No universal priority claim is made.

The [separate pair experiment](checks/pairs.py) finds negative covariance for
all $2\le i<j\le n\le100$. This computation does not prove a general theorem
about arbitrary pairs or negative association.

The count uses Ali Romman's [Apache-2.0 source](vendor/romman/README.md).
OpenAI Codex wrote the new formalization, checks and manuscript with the help
of a supplied problem statement containing proof suggestions. The paper
details this assistance and cites the earlier work.
