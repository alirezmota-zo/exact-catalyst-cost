# The resource cost of exact entanglement catalysis at second order

**Lean supplement of 27 December 2026.** [Finite-source bounds and conditional rank limits](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript now credits Vaseghi’s rank converse and distinguishes the supplement from the original proof checks.

**Ali Reza Motavalli** · Independent researcher · [ORCID](https://orcid.org/0009-0002-7640-125X)

*For Zohre*

[Paper](CatalystCost.pdf) · [LaTeX](CatalystCost.tex) · [Source and checks](CatalystCost-source-and-checks.zip) · [Verification](VERIFICATION.md) · [Revision notes](REVISION.md)

Unrefereed preprint, revised 27 December 2026. The source has a fixed, finite, nonuniform Schmidt distribution with full support, entropy $H$ and varentropy $V>0$ in bits and squared bits. Deterministic LOCC produces a pure output with fixed trace-distance error at most $\varepsilon$ and returns a finite pure catalyst exactly in product with it.

## Which coefficient changes sign?

Set $\eta=\varepsilon^2$. [Streltsov, Theorem 1 and equations (8)–(11)](https://arxiv.org/pdf/2610.13602) gives the catalytic optimum and compares it with the unassisted coefficient,

$$
 B=\sqrt{2V\ln(1/(1-\eta))},\qquad b_0=\sqrt V\,\Phi^{-1}(\eta).
$$

For $0<\eta<1$ the coefficient improves from $b_0$ to $B$. The change from loss to gain occurs only for $0<\eta<1/2$. At $\eta=1/2$ the unassisted coefficient is zero. Above that point both coefficients are positive.

## Cost at a fixed coefficient

[Sam Vaseghi, Theorem 1 and Corollaries 2–3](https://doi.org/10.5281/zenodo.24074483) gives a strict finite-budget bound for positive $b$ and the divergence of normalized logarithmic rank at $B$. His vanishing-budget result for all real $b$ implies the interior lower bound on logarithmic rank by taking subsequences. His Lemmas 4–5 and Proposition 6, equation (17), give the fidelity band, compact support and limiting convolution inequality. In his notation $q=1-\eta$ and $K_n=R_n$.

The paper proves the entropy lower bound, constructs finite catalysts and gives sharp rank asymptotics. At each fixed $b_0<b<B$, both catalyst entropy and logarithmic Schmidt rank have optimal order $\sqrt n$. At $B$, entropy still has optimal order $\sqrt n$, while logarithmic rank divided by $\sqrt n$ must diverge. The divergence can be arbitrarily slow when one can choose the yield sequence. These endpoint statements concern a limiting coefficient.

After taking the block limit $n\to\infty$ at fixed $b$, the minimum asymptotic logarithmic-rank coefficient satisfies

$$
 C(b)\sim\frac{\pi V}{\sqrt{B^2-b^2}}\qquad (b\uparrow B).
$$

## Cost for prescribed integer yields

Let $m_n$ be the yield, $D_n=nH+B\sqrt n-m_n$, and $\kappa_3$ the third central moment of the source information in bits. Put

$$
 D_{\rm crit}=-\log_2(1-\eta)-\frac{\kappa_3}{6}\left(\frac{B}{V}\right)^2,\qquad \Delta_n=D_n-D_{\rm crit}.
$$

**For bounded $D_n$ with $\liminf D_n>D_{\rm crit}$, the minimum logarithmic Schmidt rank is $\log_2 R_n^*=\Theta(n^{3/4})$.** Bounded positive deficits alone need not even be feasible. More generally, if $D_n=o(\sqrt n)$, $\Delta_n>0$ eventually and $\Delta_n\sqrt n\to\infty$, Theorem 3 gives

$$
 \log_2 R_n^*\sim\frac{\pi V n^{3/4}}{\sqrt{2B\Delta_n}}.
$$

For $(m_n-nH)/\sqrt n\to B$, the finer asymptotic in terms of the exact scalar gap $\Gamma_n$ defined in Theorem 3 assumes $\Gamma_n>0$ eventually and $\Gamma_n\exp[(BH/8V)\sqrt n]\to\infty$. The theorem leaves the rank cost unresolved when this separation fails. Theorem 4 gives necessary and sufficient bounds on integer yields up to rounding and vanishing slack.

The manuscript also gives Gaussian convolution characterizations of both resource curves, a limiting tilted sine profile, onset constants and a sequential small-error entropy law. The [verification notes](VERIFICATION.md) describe twenty finite checks and ten conditional checks in the earlier archive. The [separate supplement](formal/2026-12-27/README.md) proves necessary finite-source bounds for represented local measurement trees with branch Schmidt data and endpoint spectra supplied. Its asymptotic minimum-rank statements assume `KernelInputs`. The Gaussian limiting argument, entropy costs, full finite construction and profile rigidity remain written proofs.

**Use of AI.** The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies. OpenAI ChatGPT assisted with mathematical development, computation, formal verification and drafting. Google Gemini assisted with critique and refinement of the original work. OpenAI Codex assisted with the revisions, supplementary checks, literature comparison and typesetting.

The original material is licensed under [CC BY 4.0](LICENSE). External dependencies retain their respective licenses.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
