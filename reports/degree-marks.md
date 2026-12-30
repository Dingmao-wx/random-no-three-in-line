# How degree variation governs reconstruction of isolates

[Paper](../manuscripts/degree-marks/marks.pdf) · [Source](../manuscripts/degree-marks/marks.tex) · [Degree calculator](../manuscripts/degree-marks/degree_marks.py) · [Finite checks](../manuscripts/degree-marks/check_marks.py) · [Transcript](degree-marks-check.txt)

### Scope

Compare two ways of sampling a deterministic simple hypergraph. Each vertex is retained independently with probability $m/N$, or exactly $m$ vertices are chosen uniformly. A simulator sees the number of isolated sampled vertices and tries to produce their labelled set. The sampling rule is hidden. A different question asks how much the locations improve the success probability of the equal-prior test. Equations (1.2) and (1.3) give both costs in the same units.

Check the assumptions before using the result. The edge size is a fixed $q+1\ge3$ and the maximum number of edges through a pair must be bounded independently of $N$. The scale is $Np^q\asymp\log N$. The reference mean $h=\sum_x p\exp(-d_x p^q)$ grows to infinity with $h\le m^\alpha$ for a fixed $\alpha<1/(4(q-1))$, and the weighted slope $b$ in (1.1) has order $\log m$ and is positive. These are sufficient conditions. The square grid with all collinear triples has unbounded pair degrees. See [the grid paper, Section 6.5](../manuscripts/edge-law/edge-count.pdf#page=23) for that model.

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
