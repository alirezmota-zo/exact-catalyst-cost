# Revision of 26 December 2026

The [25 December version](https://github.com/alirezmota-zo/exact-catalyst-cost/tree/491c95a4fa75dcb2e2f11bcf29706c1b7e1d3eea) omitted conditions from the abstract and overview. The twelve numbered theorem, lemma and proposition statements are unchanged. The corrections affect what the summaries say about those results.

| Location | Revision |
| --- | --- |
| Abstract, §1 and README | Distinguish improvement at every allowed error from sign reversal only when $\eta=\varepsilon^2<1/2$. Credit [Streltsov, Theorem 1 and equations (8)–(11)](https://arxiv.org/pdf/2610.13602). |
| Abstract, §1 and README | Separate the limit at fixed coefficient from prescribed integer targets. State $\liminf D_n>D_{\rm crit}$ in the bounded-deficit case and give the exponential separation assumption for the saddle formula. The order $n^{3/4}$ refers to the logarithm of the minimum rank. |
| §§6, 9 and 11 | Make the diagonal cutoff and the local normalization of catalyst information explicit. Check the admissible Rényi orders on the entire comparator interval. Expand §9.4 to display the saddle error bound for oscillating as well as monotone deficits. |
| Prior work and references | Clarify the scope of [Pereira and Plosker, Observation 3.2](https://arxiv.org/pdf/1310.5088v2). Distinguish [Turgut’s preprint, Theorem 1](https://arxiv.org/pdf/0707.0444) from the [journal article](https://doi.org/10.1088/1751-8113/40/40/012). The proof invokes [Klimesh, Theorem 2](https://arxiv.org/pdf/0709.3680), including its zero-entry convention. |
| Supplement | Add ten conditional Lean checks and numerical tests of the scalar gap. Preserve the earlier Lean modules and dated provenance of their verification records. |

## Why bounded positive deficits do not suffice

Take the Schmidt distribution $(1/3,2/3)$ and $\eta=3/4$. The information is a constant plus a Bernoulli variable of parameter $1/3$, so $V=2/9$, $\kappa_3=2/27$ and $D_{\rm crit}=2-(\ln 4)/9>1$. Choosing $m_n=\lceil nH+B\sqrt n\rceil-1$ gives $0<D_n\le1$ for every $n$. This contradicts the necessary inequality $D_n\ge D_{\rm crit}-O(n^{-1/2})$ for sufficiently large $n$. Thus the missing condition can change feasibility. The numerical supplement checks the gap sign in this example at four finite block sizes.

No exact optimal integer yield is inferred inside the remaining rounding window. A positive scalar gap alone is insufficient to apply the rank asymptotic.
