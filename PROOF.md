# Extending continuous selections from the sets with at most n points to all finite sets

## 1. Statement

All spaces are Hausdorff. For a space X let Σ(X) be the family of all nonempty finite subsets of X, let
F_n(X) be the family of all nonempty subsets with at most n points, and let [X]ⁿ be the family of all
subsets with exactly n points, all with the Vietoris topology. A *continuous selection* for a family 𝒟 of
nonempty subsets of X is a continuous map g : 𝒟 → X with g(S) ∈ S for every S ∈ 𝒟. (If X has less than n
points, then [X]ⁿ is empty, and the empty map is a continuous selection for it.)

**Theorem A.** Let X be a Hausdorff space, n ≥ 1, and let g be a continuous selection for F_n(X). Then g
can be extended to a continuous selection for Σ(X) if and only if [X]^p has a continuous selection for
every prime number p > n.

**Theorem B.** Let X be a Hausdorff space, m > n ≥ 1, and let g be a continuous selection for F_n(X). Then
g can be extended to a continuous selection for F_m(X) if and only if [X]^p has a continuous selection for
every prime number p with n < p ≤ m.

So the condition does not depend on g. It is empty if there is no prime p with n < p ≤ m; for instance,
every continuous selection for F_3(X) extends to F_4(X).

**Corollary 1.** If F_{n+1}(X) has a continuous selection, then each continuous selection for F_n(X) can
be extended to a continuous selection for F_{n+1}(X).

**Corollary 2.** If [X]ⁿ has a continuous selection for every n ≥ 2, then Σ(X) has a continuous selection.

**Corollary 3.** Σ(X) has a continuous selection if and only if [X]^p has a continuous selection for every
prime p.

*Proof of the corollaries.* Theorem B with m = n + 1 gives Corollary 1: if n + 1 is not a prime, then the
condition is empty; if p = n + 1 is a prime, then a continuous selection for F_{n+1}(X) can be restricted
to [X]^p. Theorem A with n = 1 gives Corollary 3 and hence Corollary 2, because {x} ↦ x is a continuous
selection for F_1(X). ∎

*The questions.* Corollary 2 answers Question 50 of V. Gutev's survey *Extension of hyperspace selections*
(arXiv:2310.19085) in the affirmative. Corollary 1 answers Question 46 of the survey. This second answer
is not new: it is contained, without being mentioned, in a Lean proof of the project topology-by-example
(TBE-OP-2893, 8 December 2026), see below.

*What was known.* The following results are quoted here from the survey. If [X]³ has a continuous
selection, then every continuous selection for F_2(X) extends to F_3(X) (S. García-Ferreira, V. Gutev and
T. Nogura 2008). If F_3(X) has a continuous selection, then so has F_4(X) (Gutev and Nogura 2008). If
F_n(X) and [X]^{n+1} have continuous selections, then so has F_{n+1}(X), and if F_{2n+1}(X) has one, then
so has F_{2n+2}(X) (Gutev 2010). If [X]^p has a continuous selection for every prime p, then F_n(X) has
one for every n (J. A. Cruz Chapital 2022).

The Lean proof of TBE-OP-2893 (https://github.com/DRMacIver/topology-by-example, written by Claude under
the direction of the GitHub user lucaswiman) proves the theorem on F_n(X) and [X]^{n+1} again. Its proof
gives more than its statement: the new selection on F_{n+1}(X) extends the given one on F_n(X). It uses
our Lemma 1 for sets with n + 1 points: what we call the core is the set of the "common targets of all
contractions" there. We found the lemma and the proof below independently and saw that proof afterwards;
the lemma is theirs as well as ours.

All these results are contained in Theorem B. Theorem B itself follows from two of them by finitely many
steps: go from F_{k−1}(X) to F_k(X) for k = n + 1, …, m; if k is a prime, use the given selection for [X]^k,
otherwise the one that Cruz Chapital's theorem gives; the proof of TBE-OP-2893 extends the selection at
hand in each step. So we do not claim Theorem B as new. New are, as far as we know, Theorem A and its
corollaries for Σ(X). Continuous selections for all the families F_n(X), found one after the
other, do not give one for Σ(X) at once: a set S ∈ Σ(X) that contains a non-isolated point of X has in
each of its neighbourhoods sets with arbitrarily many points, so that continuity at S concerns all numbers
n at the same time.

"Only if" in both theorems is clear: a continuous selection for Σ(X) or for F_m(X) can be restricted to
[X]^p. In the rest of the text we prove "if".

## 2. A lemma on finite sets

In this section S is a finite set with at least two points, and G is a map that assigns to every nonempty
set R ⊊ S a point G(R) ∈ R. For an equivalence relation E on S and R ⊂ S let R/E be the set of all classes
of E that contain a point of R. We call E *coherent* if E is not the equality and

(1) if R, R′ ⊊ S are nonempty and R/E = R′/E, then G(R) and G(R′) are E-equivalent.

For instance, the relation for which all points are equivalent is coherent. Let E be coherent. We call a
set R ⊊ S *E-full* if it meets every class of E, that is, if R/E = S/E. If a point s is E-equivalent to
another point, then S \ {s} is E-full; and if {s} is a class of E, then it is not. Since E is not the
equality, there are E-full sets. By (1) the points G(R), for all E-full sets R, belong to one and the same
class of E. We denote this class by B(E).

**Lemma 1.** For any two coherent relations E₁, E₂ we have B(E₁) ⊂ B(E₂) or B(E₂) ⊂ B(E₁). Therefore the
intersection of the sets B(E) of all coherent relations E is not empty.

*Proof.* Let B₁ = B(E₁) and B₂ = B(E₂).

(a) *B₁ ∩ B₂ ≠ ∅.* If a set R ⊊ S is E₁-full and E₂-full, then G(R) ∈ B₁ ∩ B₂. Assume that there is no
such set. Then for each s ∈ S the set S \ {s} is not full for one of the two relations, and so

(2) for each s ∈ S the set {s} is a class of E₁ or a class of E₂.

Choose c such that {c} is not a class of E₁, and d such that {d} is not a class of E₂. By (2) the set {c}
is a class of E₂ and {d} is a class of E₁. So c ≠ d. There is c′ ≠ c that is E₁-equivalent to c, and c′ ≠
d because {d} is a class of E₁. There is d′ ≠ d that is E₂-equivalent to d, and d′ ≠ c because {c} is a
class of E₂. The set S \ {c, d} contains c′ and d′, so it is not empty. Let

z = G(S \ {c}), y = G(S \ {d}), x = G(S \ {c, d}).

The set S \ {c} is E₁-full and S \ {d} is E₂-full, so z ∈ B₁ and y ∈ B₂. The sets S \ {c, d} and S \ {d}
meet the same classes of E₁, because c′ belongs to both. So x and y are E₁-equivalent. In the same way,
with d′, the points x and z are E₂-equivalent. By (2) one of the following two cases occurs. If {x} is a
class of E₁, then x = y ∈ B₂; since z is E₂-equivalent to x, we get z ∈ B₁ ∩ B₂. If {x} is a class of E₂,
then x = z ∈ B₁; since y is E₁-equivalent to x, we get y ∈ B₁ ∩ B₂.

(b) Suppose that B₁ ⊄ B₂ and B₂ ⊄ B₁. Let R = S \ (B₁ ∩ B₂). By (a) we have R ≠ S. The classes of E₁
different from the class B₁ are disjoint from B₁, so they are contained in R; and R contains the nonempty
set B₁ \ B₂. So R is not empty, and it is E₁-full. In the same way R is E₂-full. Hence G(R) ∈ B₁ ∩ B₂. But
G(R) ∈ R. This is a contradiction.

So the finitely many nonempty sets B(E) form a chain with respect to inclusion, and their intersection is
the smallest of them. ∎

We call the intersection of the sets B(E) of all coherent relations the *core* of S and denote it by K(S)
or K_G(S). It is a nonempty subset of S, it depends only on the points G(R) for the nonempty sets R ⊊ S,
and it is defined without any choice. So it is transported by isomorphisms: if β : S → S′ is a bijection
and G(β(R)) = β(G(R)) for all nonempty R ⊊ S, then β maps coherent relations to coherent relations, full
sets to full sets and the sets B(E) to the corresponding sets, and K(S′) = β(K(S)).

## 3. From the primes to all numbers

**Lemma 2.** Let k ≥ 2, and let [X]^p have a continuous selection f_p for every prime p ≤ k. Then [X]^k
has a continuous selection.

(Cruz Chapital proved this for all k at once. We give a short proof to make the text self-contained.)

*Proof.* For S ∈ [X]^k consider the structure 𝔖(S) that consists of the set S and of the points f_p(R) for
all R ⊂ S for which |R| = p is a prime number. A bijection β : S → S′ is an isomorphism if β(f_p(R)) =
f_p(β(R)) for all these R.

The only automorphism of 𝔖(S) is the identity. Otherwise there is an automorphism different from the
identity, and one of its powers is an automorphism γ whose order is a prime number p. It has a cycle R
with p points, so p ≤ k. Then γ(f_p(R)) = f_p(γ(R)) = f_p(R), but γ moves all points of R.

Hence there is at most one isomorphism between two such structures. For every isomorphism class choose one
structure and a point in it, and let f(S) be the point of S that corresponds to the chosen point under the
isomorphism. Then f(β(S)) = β(f(S)) for every isomorphism β.

Let S ∈ [X]^k, and let V_x, x ∈ S, be pairwise disjoint neighbourhoods of the points x ∈ S; they may be as
small as we like. Since the maps f_p are continuous and S has only finitely many subsets, there are
neighbourhoods U_x ⊂ V_x of the points x ∈ S such that the following holds: if β(x) ∈ U_x for every x ∈ S,
then f_p(β(R)) ∈ V_{f_p(R)} for every R ⊂ S whose number of points is a prime p. Since f_p(β(R)) is one of
the points β(x), x ∈ R, and the sets V_x are disjoint, this means f_p(β(R)) = β(f_p(R)). So β is an
isomorphism of 𝔖(S) onto 𝔖(β(S)), and f(β(S)) = β(f(S)) ∈ V_{f(S)}. Every set S′ ∈ [X]^k that is close
enough to S has exactly one point in each of the sets U_x, so S′ = β(S) for such a map β. So f is
continuous. ∎

## 4. The extension

Let g be a continuous selection for F_n(X), and let m be a natural number larger than n, or m = ∞. Let
[X]^p have a continuous selection for every prime p with n < p ≤ m (for every prime p > n if m = ∞). For
the primes p ≤ n the restriction of g to [X]^p is a continuous selection. So by Lemma 2 there is a
continuous selection f_k for [X]^k for every natural number k with 2 ≤ k ≤ m. Let f_1({x}) = x.

We define G(S) for the finite sets S with 1 ≤ |S| ≤ m by recursion on |S|:

* G(S) = g(S) if |S| ≤ n;
* G(S) = f_j(K_G(S)) with j = |K_G(S)| if |S| > n.

In the second line K_G(S) is the core of S for the restriction of G to the nonempty sets R ⊊ S; there G is
defined already. Since 1 ≤ j ≤ |S| ≤ m, the map f_j exists. The map G extends g, and G(S) ∈ K_G(S) ⊂ S if
|S| > n. We show that G is continuous.

Let R be a nonempty finite set, and let 𝒱 = (V_x)_{x∈R} be a family of pairwise disjoint open sets with x
∈ V_x. We say that a finite set S′ is *𝒱-near* R if S′ ⊂ ⋃_{x∈R} V_x and S′ ∩ V_x ≠ ∅ for all x ∈ R. Then
|S′| ≥ |R|. The sets of the form {S′ : S′ is 𝒱-near R} are a base of neighbourhoods of R in Σ(X).

**Step 1.** *For every natural number k with 1 ≤ k ≤ m the restriction of G to [X]^k is continuous.* We
use induction on k. For k ≤ n this is true, because g is continuous. Let k > n and S ∈ [X]^k, and let V_x,
x ∈ S, be pairwise disjoint neighbourhoods of the points x ∈ S; they may be as small as we like. By the
induction hypothesis G is continuous on [X]^i for i < k. As in the proof of Lemma 2 we find neighbourhoods
U_x ⊂ V_x of the points x ∈ S such that, if β(x) ∈ U_x for every x ∈ S, then G(β(R)) = β(G(R)) for all
nonempty R ⊊ S. Then K_G(β(S)) = β(K_G(S)). Let j = |K_G(S)|. Since f_j is continuous at K_G(S), we can
choose the sets U_x so small that also f_j(β(K_G(S))) ∈ V_{f_j(K_G(S))}. Then G(β(S)) = f_j(β(K_G(S))) ∈
V_{G(S)}. The sets β(S) are the sets in [X]^k that are close to S.

**Step 2.** *G is continuous.* Let S be a finite set with 1 ≤ |S| ≤ m, and let U be a neighbourhood of
G(S). Let V⁰_x, x ∈ S, be pairwise disjoint open sets with x ∈ V⁰_x and V⁰_{G(S)} ⊂ U. Let R ⊂ S be
nonempty. By Step 1, and since g is continuous on F_n(X), there are open sets W^R_x ∋ x, x ∈ R, contained
in V⁰_x, such that G(S′) ∈ V⁰_{G(R)} for every finite set S′ that is (W^R_x)_{x∈R}-near R and satisfies
|S′| = |R| or |S′| ≤ n. (In the second case also |R| ≤ |S′| ≤ n, and G = g on S′ and on R.) For x ∈ S let
V_x be the intersection of the finitely many sets W^R_x with x ∈ R ⊂ S. Then

(3) if R ⊂ S is nonempty, S′ is (V_x)_{x∈R}-near R, and |S′| = |R| or |S′| ≤ n, then G(S′) ∈ V_{G(R)}.

Indeed, G(S′) ∈ V⁰_{G(R)}, and G(S′) ∈ S′ ⊂ ⋃_{x∈R} V_x. Since V_x ⊂ V⁰_x and the sets V⁰_x are disjoint,
G(S′) ∈ V_{G(R)}.

*Claim. If R ⊂ S is nonempty, S′ is (V_x)_{x∈R}-near R and |S′| ≤ m, then G(S′) ∈ V_{G(R)}.* Here S′ may
have any number of points up to m, while the sets V_x are fixed. For R = S the claim shows that G is
continuous at S, because V_{G(S)} ⊂ U.

We prove the claim by induction on |S′|, for all nonempty R ⊂ S at the same time. Because of (3) we may
assume that |S′| > |R| and |S′| > n. For y ∈ S′ let π(y) be the point x ∈ R with y ∈ V_x. Let E be the
equivalence relation on S′ for which y and y′ are equivalent if and only if π(y) = π(y′). Since |S′| >
|R|, it is not the equality. Let R₁ ⊊ S′ be nonempty. Then π(R₁) is a nonempty subset of S, R₁ is
(V_x)_{x∈π(R₁)}-near π(R₁), and |R₁| < |S′|. So by the induction hypothesis G(R₁) ∈ V_{G(π(R₁))}, that is,

(4) π(G(R₁)) = G(π(R₁)).

If also R₂ ⊊ S′ is nonempty and R₁/E = R₂/E, then π(R₁) = π(R₂), and so π(G(R₁)) = π(G(R₂)) by (4). So E
is coherent for the restriction of G to the nonempty sets R₁ ⊊ S′. If R₁ is E-full, then π(R₁) = π(S′) =
R, and π(G(R₁)) = G(R) by (4). So the class B(E) is the set of all y ∈ S′ with π(y) = G(R). Since |S′| >
n, we have G(S′) ∈ K_G(S′) ⊂ B(E). So π(G(S′)) = G(R), that is, G(S′) ∈ V_{G(R)}. This proves the claim.

For m = ∞ the map G is a continuous selection for Σ(X), and for a natural number m it is one for F_m(X).
This proves Theorems A and B. ∎

## 5. A remark

No prime can be left out in Theorem A. For every prime p there is a zero-dimensional scattered Hausdorff
space X such that F_n(X) has a continuous selection for all n < p and [X]^q has one for all primes q ≠ p,
but not for q = p. This is the case P = {p} of the theorem in
https://github.com/m5991/selections-every-prime. It is not used here.
