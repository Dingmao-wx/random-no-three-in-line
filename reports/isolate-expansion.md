# Beyond the Poisson limit for isolates in induced hypergraphs

[Ten-page draft](../manuscripts/isolate-expansion/expansion.pdf) · [Source](../manuscripts/isolate-expansion/expansion.tex) · [Exact audit](../manuscripts/isolate-expansion/check_expansion.py) · [Output](isolate-expansion-check.txt)

## Applying the expansion

1. Use a simple fixed $(q+1)$-uniform host, $q\ge2$ fixed, on $N$ vertices. Its pair degrees must be uniformly bounded and its minimum vertex degree at least $bN$ for a fixed $b>0$. At expected sample size $m$ put $p=m/N$ and $T=Np^q$. Require $T$ of order $\log N$ and expected isolate count bounded above and away from zero. For a one-site test of the latter, sum $p\exp(-d_x p^q)$ over the vertices by Lemma 2.2.
2. For higher ranks check (2), the diffuseness inequality, which is automatic in the regular case. Form the graph (4) using the number of *identical sets* shared between two links. This differs from the common-neighbour matrix in (3).
3. Start with independent Poisson variables of the correct isolate means. For each connected set of two through $q$ vertices in that graph use its joint isolation probability in the exponential in (5). One can instead use the positive component process of Theorem 1.1. The additional pair term is signed and has different coefficients under independent and fixed-size sampling. Section 2 computes the required probabilities from finite expansions of log avoidance and a change of sampling rule.
4. Under regularity use Corollary 1.3 for the leading count error and the spectral test. A small nonconstant eigenvalue alone does not control the effect of identical links. Use the exact means in the reference law, even when computing the error coefficients from asymptotic means.

## What to audit

* **Lemma 2.2.** The coefficient functional has a negative centred second moment. Check the linear and quadratic terms after changing to Euler derivatives. They give the residual $-1/m$ in the fixed-size count coefficient.
* **Lemma 3.1.** A third constraint can fit inside the union of two intersecting links. Inspect the two counts for repeated and new anchor labels. Using only the number of intersecting pairs can miss a short mixed pattern.
* **Lemma 3.2 and Section 4.** For a partition of $s$ slots into $s-a$ blocks, the indicated short-set charge is paid only after multiplication by a factor of order $p^a$ up to polylogarithms. Check that the summation allows repeated labels between blocks in the exponential and removes those repetitions at the claimed cost.
* **Section 5.** Compare the full correction with its count projection. At the finer scale, condition on the count and remove the actual one-site marginals. These are different operations.
* **Section 6.** The necessity example rules out deleting the last term with the rest of this expansion fixed. It gives no impossibility result for other ways to describe a group of coincident links.

The [earlier work on prediction](../manuscripts/linear-paths/linear-paths.pdf) asks for conditional future lifetimes. The [boundary article](../manuscripts/edge-law/edge-count.pdf) treats a different unbounded-codegree geometry. This manuscript applies to neither the full collinear-triple host nor the deterministic extremal problem.

Run `python -B manuscripts/isolate-expansion/check_expansion.py` from the repository root. The script compares 2,203 fixed-size joint probabilities with explicit subset enumeration. It also checks mixed coefficients, the three-class example and the lifted designs for $q=2,3,4$. These are exact finite identities. The asymptotic results remain research claims for independent review.

## Lean scope

[Module](../lean/IsolateExpansion.lean) · [Statements](isolate-expansion-statements.txt) · [Axiom report](isolate-expansion-axioms.txt)

The first two lemmas check the negative quadratic moment and the cross term in the fixed-size log shift. The two decompositions separate the same interaction from the two count coefficients. The finite weighted results give the Gram identity, the common-neighbour row mean and the fixed-size row mean for symmetric matrices with constant weighted row sums.

For Corollary 1.3 take U to be the centred codegree matrix divided by N. In the spectral lemmas the Gram matrix is U times its transpose, hence R/N in the manuscript notation. The lower bound uses an eigenvector with unit squared norm and the entry cap B²/N for this Gram matrix. The upper bound takes the squared operator inequality as input and uses Cauchy–Schwarz twice. The module proves the finite inequalities for these inputs. It assumes the spectral data and does not prove the asymptotic expansion, the coefficient extraction estimates or the component approximation.

Inside `lean/` with the pinned dependencies run

~~~sh
lake build IsolateExpansion
lake env lean --trust=0 CheckIsolateExpansion.lean
lake env lean --trust=0 PrintIsolateExpansion.lean
~~~
