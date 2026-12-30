# Continuous selections for finite sets: every selection extends as far as the prime numbers allow

For a Hausdorff space X let Σ(X) be the family of its nonempty finite subsets, F_n(X) the family of its
nonempty subsets with at most n points, and [X]ⁿ the family of its subsets with exactly n points, with the
Vietoris topology. A *continuous selection* for such a family 𝒟 is a continuous map g : 𝒟 → X with g(S) ∈
S for every S ∈ 𝒟.

**Theorem A.** Let g be a continuous selection for F_n(X), n ≥ 1. Then g can be extended to a continuous
selection for Σ(X) if and only if [X]^p has a continuous selection for every prime p > n.

**Theorem B.** Let g be a continuous selection for F_n(X), and m > n ≥ 1. Then g can be extended to a
continuous selection for F_m(X) if and only if [X]^p has a continuous selection for every prime p with n <
p ≤ m.

So Σ(X) has a continuous selection if and only if [X]^p has one for every prime p. This answers Question
50 of V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2, Section 6), for which we
found no earlier answer.

| Question | The paper asks | Answer | Lean |
|---|---|---|---|
| 50 | If [X]ⁿ has a continuous selection for every n ≥ 2, does Σ(X) have one? | yes; the primes n are enough | `question_50` |
| 46 | If F_{n+1}(X) has a continuous selection for some n > 2, can each continuous selection for F_n(X) be extended to one for F_{n+1}(X)? In particular, for n = 3? | yes; for n = 3 no assumption is needed. **Not new**: contained in a Lean proof of another project of 8 December 2026, see below | `question_46` |

* [PROOF.md](PROOF.md): the complete proof, about four pages. The main step is a short lemma on finite
  sets (Lemma 1).
* [ExtendSelections.lean](ExtendSelections.lean): the same proof in Lean 4 with Mathlib. Theorem A is
  `extends_iff`, Theorem B is `extends_finiteFamily_iff`, and `hasSelection_finiteSets_iff` says that Σ(X)
  has a continuous selection if and only if [X]^p has one for every prime p.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | Theorems A and B and the two answers. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | The remark in Section 5 of PROOF.md (no prime can be left out). |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take about one minute after the download. [check/results.txt](check/results.txt) is the output
of our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
[X]ⁿ (`exactFamily`) and Σ(X) (`finiteSets`) are ours; they stand at the top of the Lean file. In Lean a
selection is a map on all subsets of X that is continuous on the family, and "G extends g" means that they
agree on F_n(X). An equivalence relation on a finite set is given there by a map whose fibres are the
classes.

## What is not ours

**The questions** are from Gutev's survey.

**Earlier results.** All of them are contained in Theorem B.

* If [X]³ has a continuous selection, then every continuous selection for F₂(X) extends to F₃(X)
  (García-Ferreira, Gutev and Nogura 2008).
* If F₃(X) has a continuous selection, then so has F₄(X) (Gutev and Nogura 2008).
* If F_n(X) and [X]^{n+1} have continuous selections, then so has F_{n+1}(X); if F_{2n+1}(X) has one, then
  so has F_{2n+2}(X) (Gutev 2010).
* If [X]^p has a continuous selection for every prime p, then F_n(X) has one for every n (Cruz Chapital
  2022). That prime numbers are what matters is his discovery.

**The answer to Question 46 and the main lemma.** The project
[topology-by-example](https://github.com/DRMacIver/topology-by-example) proved Gutev's theorem on F_n(X)
and [X]^{n+1} again in Lean (TBE-OP-2893, 8 December 2026, written by Claude under the direction of the
GitHub user lucaswiman). In that proof the new selection extends the given one, which answers Question 46,
although the question is not mentioned. The proof uses our Lemma 1 for sets with n + 1 points. We found
the lemma and the extension independently and saw that proof on 30 December, after ours was finished.

**Theorem B is a consequence of earlier results.** One can go from F_{k−1}(X) to F_k(X) for k = n + 1, …,
m, one step at a time, with the theorem of Cruz Chapital if k is not a prime and with the extension in the
proof of TBE-OP-2893. We noticed this only after the first version of this page.

**What we add:** Theorem A, that is, one can go to all finite sets at once, and the exact condition for
this: the primes p > n. Finitely many steps are not enough for this, because near a finite set there are
sets with arbitrarily many points. We also give one proof for both theorems.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Questions 43–54, Theorems 6.1–6.14 | the arXiv version read, the journal version not |
| J. A. Cruz Chapital, *Continuous selections and prime numbers*, Topology Appl. 305 (2022), arXiv:2004.08496 | the theorem on prime numbers | the arXiv version read, the journal version not |
| topology-by-example, TBE-OP-2893, `Opit2Ch01To17.lean` and `GeneralLayer035.lean` (December 2026) | Question 46; the lemma for n + 1 points | the statements and the main steps read, not compiled |
| S. García-Ferreira, V. Gutev and T. Nogura, *Extensions of 2-point selections*, New Zealand J. Math. 38 (2008) | from F₂ to F₃ | quoted from the survey |
| V. Gutev and T. Nogura, *Weak selections and flows in networks*, Comment. Math. Univ. Carolin. 49 (2008) | from F₃ to F₄ | quoted from the survey |
| V. Gutev, *Selections and hyperspaces of finite sets*, Topology Appl. 157 (2010) | from F_n and [X]^{n+1} to F_{n+1}; from F_{2n+1} to F_{2n+2} | quoted from the survey |

## How this was made

AI agents (Claude, by Anthropic) found the theorems and this proof, wrote the Lean file and wrote this
text, on 30 December 2026. Other AI agents that saw nothing but the statement and the proof searched it
for an error; they found it correct and named places that were too short, which are repaired. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
