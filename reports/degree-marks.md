# How degree variation governs reconstruction of isolates

[Paper](../manuscripts/degree-marks/marks.pdf) · [Source](../manuscripts/degree-marks/marks.tex) · [Degree calculator](../manuscripts/degree-marks/degree_marks.py) · [Finite checks](../manuscripts/degree-marks/check_marks.py) · [Transcript](degree-marks-check.txt)

### Scope

Compare two ways of sampling a deterministic simple hypergraph. Each vertex is retained independently with probability $m/N$, or exactly $m$ vertices are chosen uniformly. A simulator sees the number of isolated sampled vertices and tries to produce their labelled set. The sampling rule is hidden. A different question asks how much the locations improve the success probability of the equal-prior test. Equations (1.2) and (1.3) give both costs in the same units.

For Sections 1–6 check the assumptions before using the degree calculator. The edge size is a fixed $q+1\ge3$ and the maximum number of edges through a pair must be bounded independently of $N$. The scale is $Np^q\asymp\log N$. The reference mean $h=\sum_x p\exp(-d_x p^q)$ grows to infinity with $h\le m^\alpha$ for a fixed $\alpha<1/(4(q-1))$, and the weighted slope $b$ in (1.1) has order $\log m$ and is positive. These are sufficient conditions. The square grid with all collinear triples has unbounded pair degrees. Use the separate result below for that model.

### Long lines

[Section 7](../manuscripts/degree-marks/marks.pdf#page=11) and its [source](../manuscripts/degree-marks/lines.tex) treat all triples on a family of lines intersecting pairwise in at most one point. Check (7.1), (7.2), a mean negative log slope of order $\log m$ and a weighted standard deviation $s$ of this slope bounded above and away from zero. Compute both from the actual line product. The degree histogram need not suffice.

For a square grid with $m/n$ tending to a point strictly between $\pi/\sqrt{12}$ and $\pi/\sqrt{6}$, this gives the leading reconstruction cost $\phi(1)hs^2/(2m)$ and the same gain in equal-prior testing. Preserving the count instead costs $bsh/(2\pi m)$ to leading order. Here $h$ is the independent model's exact expected number of isolates. The critical window is treated separately in the [grid paper](../manuscripts/edge-law/edge-count.pdf). The two endpoints are excluded. This concerns random sampling, with no extremal bound on sets avoiding every collinear triple.

For review, check the following steps in order.

1. In Lemma 7.3 the two neighbor lists are disjoint after the joining lines are dropped. In (7.5) conditioning on a change must leave at most two pencil centers, even for a label previously forced present.
2. Proposition 7.4 exponentiates the entire signed pair term, including its diagonal. Discarding repeated products too early would leave an error of order $h^4/m^2$ up to subpower factors. The claimed bound is $h^3/m^2$ up to these factors.
3. In (7.6) the inverse binomial average is bounded at scale $\sqrt m$ in fixed dimension. The required degree depends on the fixed gap $\tau$ from the exponent $1/2$. Clipping in Section 7.4 uses a different threshold from Section 3.
4. The corollary uses the spatial theorem and single-site estimates of the linked grid manuscript. That dependency and the probability estimates need independent review.

Run [check_lines.py](../manuscripts/degree-marks/check_lines.py) with Python 3.10 or later. It checks inversion pattern by pattern with rational arithmetic, the first two derivatives of the exact one-site formula and a product-test version of the thinning identities. [Output](degree-marks-lines-check.txt). These finite tests do not check asymptotic errors.

### Computing the leading terms

In the manuscript directory, use Python 3.10 or later. The function below accepts a dictionary mapping each degree to the number of vertices of that degree.

~~~python
from degree_marks import estimate

def leading_errors(histogram, q, sample_size):
    r = estimate(histogram, q, sample_size, modes=4096)
    return (r["scaled_deficiency"]/r["scale"],
            r["scaled_equal_gain"]/r["scale"],
            r["scaled_truncation"]/r["scale"])
~~~

The third number bounds the truncation of the Fourier series in each leading term in exact arithmetic. It excludes roundoff and the asymptotic remainder in the theorem. The function uses ordinary floating point. Check sensitivity to precision if the mean is close to an integer, if the fractional part has few reliable digits or if the mark variance is small. The calculator cannot check codegrees or certify a sequence of hosts. A regular host has zero mark variance, in which case the result gives only a small additive bound. Small numerical output cannot certify exact sufficiency.

### Reading the proof

1. [Lemma 2.1](../manuscripts/degree-marks/marks.pdf#page=3) uses weighted link overlaps. Two identical links are allowed. In the conditional coupling only the root is inserted, and losses at other sites are bounded under their original isolation event.
2. The signed binomial third moment in (2.2) is essential. An absolute third moment loses a power of the sample size. The interpolation step uses any $\alpha<\lambda<1/(2(q-1))-\alpha$ and sufficiently many fixed nodes.
3. [Section 4](../manuscripts/degree-marks/marks.pdf#page=7) can be used separately whenever (3.3) is available with bounded centered marks. The two root contributions have the same orientation even for an asymmetric law. The finite interpolation identity (4.1) gives a periodic correction calculated from the distribution modulo one.
4. [Section 5](../manuscripts/degree-marks/marks.pdf#page=9) constructs connected linear triple systems for all the limit laws in Theorem 1.2. The auxiliary sum uses independent draws from the degree weights. It is distinct from the random isolate count itself. [Corollary 6.1](../manuscripts/degree-marks/marks.pdf#page=10) identifies exactly which information is visible in the resulting periodic function.

### Reproduction

Run `python -B manuscripts/degree-marks/check_marks.py` at the repository root. It integrates the threshold coupling with fractions on the Fano plane and on a host with identical links. It checks 396 interpolated second differences and 690 periodic identities with rational arithmetic. A separate floating-point check compares Fourier evaluation to these exact answers and sums the two Poisson examples on page 2. These tests leave the asymptotic argument for independent review. Compile marks.tex with pdflatex three times, with shell escape disabled.

This is an independent-review draft. The binary testing reduction and canonical representation of infinitely divisible laws are classical. The finite deletion argument and the use of two count roots build on earlier project papers as identified in the text. Priority has not been established.

### Lean checks

[Module](../lean/DegreeMarks.lean) · [Statements](degree-marks-statements.txt) · [Axiom report](degree-marks-axioms.txt)

* `span_formula` sums the distances to the integers from $-n$ to $n$ for a real argument in that interval, counting zero once. `periodic_identity` proves (4.1) for a finite centered law and any cutoff containing all the shifted arguments. For a finite support all terms beyond such a cutoff have constant weak sign before averaging, so their centered gains vanish.
* `H_bounds`, `H_period`, `H_even`, `H_zero`, `variance_error` and `zero_phase` give properties of the interpolation error. The last lemma assumes strictly positive mass on each index in the support.
* `score_split` verifies the conditional decomposition in Section 3 with $r=q/b^2$. The two interpolation lemmas check scalar exponent inequalities. The probabilistic estimates, decision-theoretic reduction, limiting argument and realisation theorem remain paper proofs.

From the lean directory run

~~~sh
lake build DegreeMarks
lake env lean --trust=0 CheckDegreeMarks.lean
lake env lean --trust=0 PrintDegreeMarks.lean
~~~

### Lean checks for Section 7

[LineMarks.lean](../lean/LineMarks.lean) has ten finite results. [Statements](degree-marks-lines-statements.txt) and [axioms](degree-marks-lines-axioms.txt) are recorded separately.

* `average_basis` and `average_inverse` prove a right inverse of binomial averaging on every real polynomial of degree at most $N$, including the constant and degree $N$ cases. The normalized binomial coefficient at size $k$ maps to a monomial in the retention probability. This is an exact identity independent of the asymptotic scale.
* `quad_identity` and `quad_zero` check the quadratic correction given the binomial variance. `mixture_bound` propagates a uniform conditional replacement error through a finite signed sum in the absolute mass norm.
* `identify_bit`, `line_factor`, `pair_coefficient`, `score_split` and `exponent_gaps` check individual algebraic steps. In the score split, $d$ denotes the expected second log derivative divided by the square of the mean slope.

The conditional coupling, approximation error, uniform inverse norm, grid limit and decision formulas are paper arguments. These checks do not constitute a formal proof of Theorem 7.1 or Corollary 7.2.

~~~sh
lake build LineMarks
lake env lean --trust=0 CheckLineMarks.lean
lake env lean --trust=0 PrintLineMarks.lean
~~~
