import Mathlib

/-!
# Extending continuous selections from the sets with at most `n` points to all finite sets

For a Hausdorff space `X` consider the family `F_n(X)` of its nonempty subsets with at most `n`
points, the family `[X]ⁿ` of its subsets with exactly `n` points and the family `Σ(X)` of all its
nonempty finite subsets, with the Vietoris topology. A continuous selection for such a family `D`
is a continuous map `g : D → X` with `g S ∈ S` for every `S`.

Main results:

* `extends_iff` (Theorem A): a continuous selection for `F_n(X)` extends to one for `Σ(X)` if and
  only if `[X]ᵖ` has a continuous selection for every prime `p > n`;
* `extends_finiteFamily_iff` (Theorem B): it extends to one for `F_m(X)` if and only if `[X]ᵖ` has a
  continuous selection for every prime `p` with `n < p ≤ m`;
* `question_46`, `question_50`: answers to the questions with these numbers in V. Gutev, *Extension
  of hyperspace selections*, arXiv:2310.19085v2;
* `hasSelection_finiteSets_iff`: `Σ(X)` has a continuous selection if and only if `[X]ᵖ` has one for
  every prime `p`.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used.
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `[X]ⁿ`: the subsets of `X` with exactly `n` points. -/
def exactFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.encard = n}

/-- `Σ(X)`: the nonempty finite subsets of `X`. -/
def finiteSets (X : Type*) : Set (Set X) :=
  {s | s.Nonempty ∧ s.Finite}

open Topology Filter

namespace FiniteSets

/-! ### Lemma 2, finite part: a structure with choices for all primes is rigid -/

section Rigid

/-- A permutation of a finite set that is compatible with a choice from all sets with a prime
number of points is the identity. -/
theorem rigid {n : ℕ} (k : Finset (Fin n) → Fin n)
    (hk : ∀ Q : Finset (Fin n), Q.card.Prime → k Q ∈ Q)
    (g : Equiv.Perm (Fin n))
    (hg : ∀ Q : Finset (Fin n), Q.card.Prime → k (Q.map g.toEmbedding) = g (k Q)) : g = 1 := by
  by_contra hne
  have h1 : orderOf g ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have hpos : 0 < orderOf g := orderOf_pos g
  obtain ⟨m, hm⟩ := hpd
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at hm
    omega
  have hh : orderOf (g ^ m) = p := by
    rw [orderOf_pow' g hm0, hm, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  -- powers of `g` are compatible with the choice, too
  have hpow : ∀ j : ℕ, ∀ Q : Finset (Fin n), Q.card.Prime →
      k (Q.map (g ^ j).toEmbedding) = (g ^ j) (k Q) := by
    intro j
    induction j with
    | zero =>
      intro Q _
      have : Q.map (g ^ 0).toEmbedding = Q := by
        rw [pow_zero]
        ext x
        constructor
        · intro h
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
          exact hy
        · exact fun h => Finset.mem_map.2 ⟨x, h, rfl⟩
      rw [this, pow_zero]
      rfl
    | succ j ih =>
      intro Q hQ
      have : Q.map (g ^ (j + 1)).toEmbedding = (Q.map (g ^ j).toEmbedding).map g.toEmbedding := by
        rw [Finset.map_map, pow_succ']
        rfl
      rw [this, hg _ (by rwa [Finset.card_map]), ih Q hQ, pow_succ']
      rfl
  have hne' : g ^ m ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hh
    exact hp.one_lt.ne hh
  obtain ⟨x, hx⟩ : ∃ x, (g ^ m) x ≠ x := by
    by_contra h
    push Not at h
    exact hne' (Equiv.ext h)
  have hcyc := Equiv.Perm.isCycle_cycleOf (g ^ m) hx
  have hcard : ((g ^ m).cycleOf x).support.card = p := by
    rw [← hcyc.orderOf]
    have h2 : orderOf ((g ^ m).cycleOf x) ∣ p := by
      rw [← hh]
      exact Equiv.Perm.orderOf_cycleOf_dvd_orderOf _ _
    rcases (Nat.dvd_prime hp).1 h2 with h3 | h3
    · exact absurd (orderOf_eq_one_iff.1 h3) hcyc.ne_one
    · exact h3
  have hinv : ((g ^ m).cycleOf x).support.map (g ^ m).toEmbedding =
      ((g ^ m).cycleOf x).support := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
    rw [Equiv.Perm.mem_support_cycleOf_iff] at hz ⊢
    exact ⟨Equiv.Perm.sameCycle_apply_right.2 hz.1, hz.2⟩
  have hpr : ((g ^ m).cycleOf x).support.card.Prime := hcard ▸ hp
  have h4 := hpow m _ hpr
  rw [hinv] at h4
  have h5 := hk _ hpr
  rw [Equiv.Perm.mem_support_cycleOf_iff] at h5
  have h6 : k ((g ^ m).cycleOf x).support ∈ (g ^ m).support := (h5.1.mem_support_iff).1 h5.2
  exact (Equiv.Perm.mem_support.1 h6) h4.symm

end Rigid

/-! ### Lemma 1: the forced classes form a chain, and the core is not empty -/

section Core

variable {X : Type*} [DecidableEq X] {G : Finset X → X} {S : Finset X}

/-- An equivalence relation `E` on `S` is given by a map `π`: two points are equivalent if they have
the same image. The relation is coherent: `π` is not injective on `S`, and for the nonempty proper
parts `R` of `S` the point `π (G R)` depends only on `π '' R`. -/
def Coherent (G : Finset X → X) (S : Finset X) (π : X → X) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ π a = π b) ∧ ∀ R R' : Finset X, R ⊂ S → R' ⊂ S → R.Nonempty →
    R'.Nonempty → R.image π = R'.image π → π (G R) = π (G R')

open Classical in
/-- The core `K(S)`: the points of `S` that lie in the forced class `B(E)` of every coherent
relation. -/
noncomputable def core (G : Finset X → X) (S : Finset X) : Finset X :=
  S.filter fun s => ∀ π : X → X, Coherent G S π → ∀ R : Finset X, R ⊂ S → R.Nonempty →
    R.image π = S.image π → π (G R) = π s

theorem mem_core {s : X} : s ∈ core G S ↔ s ∈ S ∧ ∀ π : X → X, Coherent G S π →
    ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π = S.image π → π (G R) = π s := by
  simp [core]

theorem core_subset : core G S ⊆ S := fun _ h => (mem_core.1 h).1

theorem image_erase {π : X → X} {s t : X} (ht : t ∈ S) (hne : t ≠ s) (h : π t = π s) :
    (S.erase s).image π = S.image π := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  by_cases hus : u = s
  · rw [hus, ← h]
    exact Finset.mem_image_of_mem π (Finset.mem_erase.2 ⟨hne, ht⟩)
  · exact Finset.mem_image_of_mem π (Finset.mem_erase.2 ⟨hus, hu⟩)

/-- For a coherent map there is a value `c` that is taken at `G R` for all proper parts `R` of `S`
with the full image. -/
theorem Coherent.exists_value {π : X → X} (h : Coherent G S π) : ∃ c, (∃ R, R ⊂ S ∧ R.Nonempty ∧
    R.image π = S.image π) ∧ ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π = S.image π →
      π (G R) = c := by
  obtain ⟨⟨a, ha, b, hb, hab, hπ⟩, hc⟩ := h
  have h1 : S.erase a ⊂ S := Finset.erase_ssubset ha
  have h2 : (S.erase a).Nonempty := ⟨b, Finset.mem_erase.2 ⟨hab.symm, hb⟩⟩
  have h3 : (S.erase a).image π = S.image π := image_erase hb hab.symm hπ.symm
  exact ⟨π (G (S.erase a)), ⟨_, h1, h2, h3⟩, fun R hR hRne hRi =>
    hc R _ hR h1 hRne h2 (hRi.trans h3.symm)⟩

/-- First part of the finite lemma: two of the forced classes have a common point. -/
theorem exists_common (hG : ∀ R : Finset X, R ⊂ S → R.Nonempty → G R ∈ R) {π₁ π₂ : X → X}
    (h₁ : Coherent G S π₁) (h₂ : Coherent G S π₂) {c₁ c₂ : X}
    (hc₁ : ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π₁ = S.image π₁ → π₁ (G R) = c₁)
    (hc₂ : ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π₂ = S.image π₂ → π₂ (G R) = c₂) :
    ∃ s ∈ S, π₁ s = c₁ ∧ π₂ s = c₂ := by
  by_cases h : ∃ s ∈ S, (∃ t ∈ S, t ≠ s ∧ π₁ t = π₁ s) ∧ ∃ t ∈ S, t ≠ s ∧ π₂ t = π₂ s
  · obtain ⟨s, hs, ⟨t, ht, hts, h1⟩, u, hu, hus, h2⟩ := h
    have hR : S.erase s ⊂ S := Finset.erase_ssubset hs
    have hne : (S.erase s).Nonempty := ⟨t, Finset.mem_erase.2 ⟨hts, ht⟩⟩
    exact ⟨G (S.erase s), hR.subset (hG _ hR hne), hc₁ _ hR hne (image_erase ht hts h1),
      hc₂ _ hR hne (image_erase hu hus h2)⟩
  · have triv : ∀ s ∈ S, (∀ t ∈ S, π₁ t = π₁ s → t = s) ∨ ∀ t ∈ S, π₂ t = π₂ s → t = s := by
      intro s hs
      by_contra h'
      push Not at h'
      obtain ⟨⟨t, ht, h1, h2⟩, u, hu, h3, h4⟩ := h'
      exact h ⟨s, hs, ⟨t, ht, h2, h1⟩, u, hu, h4, h3⟩
    obtain ⟨⟨c, hc, c', hc', hcc, hπc⟩, coh₁⟩ := h₁
    obtain ⟨⟨d, hd, d', hd', hdd, hπd⟩, coh₂⟩ := h₂
    have tc : ∀ t ∈ S, π₂ t = π₂ c → t = c :=
      (triv c hc).resolve_left fun h => hcc (h c' hc' hπc.symm).symm
    have td : ∀ t ∈ S, π₁ t = π₁ d → t = d :=
      (triv d hd).resolve_right fun h => hdd (h d' hd' hπd.symm).symm
    have hcd : c ≠ d := by
      rintro rfl
      exact hcc (td c' hc' hπc.symm).symm
    have hc'd : c' ≠ d := by
      rintro rfl
      exact hcc (td c hc hπc)
    have hd'c : d' ≠ c := by
      rintro rfl
      exact hdd (tc d hd hπd)
    have hPc : S.erase c ⊂ S := Finset.erase_ssubset hc
    have hPd : S.erase d ⊂ S := Finset.erase_ssubset hd
    have hT : (S.erase c).erase d ⊂ S := (Finset.erase_subset _ _).trans_ssubset hPc
    have nc : (S.erase c).Nonempty := ⟨c', Finset.mem_erase.2 ⟨hcc.symm, hc'⟩⟩
    have nd : (S.erase d).Nonempty := ⟨d', Finset.mem_erase.2 ⟨hdd.symm, hd'⟩⟩
    have nT : ((S.erase c).erase d).Nonempty :=
      ⟨c', Finset.mem_erase.2 ⟨hc'd, Finset.mem_erase.2 ⟨hcc.symm, hc'⟩⟩⟩
    have hz := hc₁ _ hPc nc (image_erase hc' hcc.symm hπc.symm)
    have hy := hc₂ _ hPd nd (image_erase hd' hdd.symm hπd.symm)
    have h1 : π₁ (G ((S.erase c).erase d)) = π₁ (G (S.erase d)) := by
      refine coh₁ _ _ hT hPd nT nd ?_
      rw [Finset.erase_right_comm]
      exact image_erase (Finset.mem_erase.2 ⟨hc'd, hc'⟩) hcc.symm hπc.symm
    have h2 : π₂ (G ((S.erase c).erase d)) = π₂ (G (S.erase c)) := by
      refine coh₂ _ _ hT hPc nT nc ?_
      exact image_erase (Finset.mem_erase.2 ⟨hd'c, hd'⟩) hdd.symm hπd.symm
    have hx : G ((S.erase c).erase d) ∈ S := hT.subset (hG _ hT nT)
    have hzS : G (S.erase c) ∈ S := hPc.subset (hG _ hPc nc)
    have hyS : G (S.erase d) ∈ S := hPd.subset (hG _ hPd nd)
    rcases triv _ hx with h3 | h3
    · have h4 := h3 _ hyS h1.symm
      exact ⟨_, hzS, hz, by rw [← h2, ← h4, hy]⟩
    · have h4 := h3 _ hzS h2.symm
      exact ⟨_, hyS, by rw [← h1, ← h4, hz], hy⟩

/-- Second part of the finite lemma: the forced classes form a chain. -/
theorem chain (hG : ∀ R : Finset X, R ⊂ S → R.Nonempty → G R ∈ R) {π₁ π₂ : X → X}
    (h₁ : Coherent G S π₁) (h₂ : Coherent G S π₂) {c₁ c₂ : X}
    (hc₁ : ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π₁ = S.image π₁ → π₁ (G R) = c₁)
    (hc₂ : ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π₂ = S.image π₂ → π₂ (G R) = c₂) :
    (∀ s ∈ S, π₁ s = c₁ → π₂ s = c₂) ∨ ∀ s ∈ S, π₂ s = c₂ → π₁ s = c₁ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha1, ha2⟩, b, hb, hb2, hb1⟩ := h
  obtain ⟨s, hs, hs1, hs2⟩ := exists_common hG h₁ h₂ hc₁ hc₂
  let R := S.filter fun s => ¬(π₁ s = c₁ ∧ π₂ s = c₂)
  have haR : a ∈ R := Finset.mem_filter.2 ⟨ha, fun h => ha2 h.2⟩
  have hbR : b ∈ R := Finset.mem_filter.2 ⟨hb, fun h => hb1 h.1⟩
  have hR : R ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have : s ∈ R := h ▸ hs
    exact (Finset.mem_filter.1 this).2 ⟨hs1, hs2⟩
  have full : ∀ (π : X → X) (e : X), e ∈ R → (∀ u ∈ S, u ∉ R → π u = π e) →
      R.image π = S.image π := by
    intro π e he hu
    refine Finset.Subset.antisymm (Finset.image_subset_image hR.subset) fun x hx => ?_
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.1 hx
    by_cases huR : u ∈ R
    · exact Finset.mem_image_of_mem π huR
    · rw [hu u huS huR]
      exact Finset.mem_image_of_mem π he
  have hnot : ∀ u ∈ S, u ∉ R → π₁ u = c₁ ∧ π₂ u = c₂ := by
    intro u hu huR
    by_contra h'
    exact huR (Finset.mem_filter.2 ⟨hu, h'⟩)
  have h1 := hc₁ R hR ⟨a, haR⟩ (full π₁ a haR fun u hu huR => (hnot u hu huR).1.trans ha1.symm)
  have h2 := hc₂ R hR ⟨a, haR⟩ (full π₂ b hbR fun u hu huR => (hnot u hu huR).2.trans hb2.symm)
  exact (Finset.mem_filter.1 (hG R hR ⟨a, haR⟩)).2 ⟨h1, h2⟩

/-- **The finite lemma.** There is a point of `S` that agrees with all coherent maps. -/
theorem core_nonempty (hG : ∀ R : Finset X, R ⊂ S → R.Nonempty → G R ∈ R) (hS : S.Nonempty) :
    (core G S).Nonempty := by
  classical
  by_cases h : ∃ π, Coherent G S π
  · -- the smallest forced class
    have hval : ∀ π, ∃ c, Coherent G S π → (∃ R, R ⊂ S ∧ R.Nonempty ∧ R.image π = S.image π) ∧
        ∀ R : Finset X, R ⊂ S → R.Nonempty → R.image π = S.image π → π (G R) = c := by
      intro π
      by_cases hπ : Coherent G S π
      · obtain ⟨c, hc⟩ := hπ.exists_value
        exact ⟨c, fun _ => hc⟩
      · exact ⟨π (G S), fun h => absurd h hπ⟩
    choose c hc using hval
    let N : Set ℕ := {k | ∃ π, Coherent G S π ∧ (S.filter fun s => π s = c π).card = k}
    have hN : N.Nonempty := by
      obtain ⟨π, hπ⟩ := h
      exact ⟨_, π, hπ, rfl⟩
    obtain ⟨π, hπ, hcard⟩ := Nat.sInf_mem hN
    obtain ⟨⟨R, hR, hRne, hRi⟩, hval⟩ := hc π hπ
    refine ⟨G R, mem_core.2 ⟨hR.subset (hG R hR hRne), fun π' hπ' R' hR' hR'ne hR'i => ?_⟩⟩
    rw [(hc π' hπ').2 R' hR' hR'ne hR'i]
    have h1 : ∀ s ∈ S, π s = c π → π' s = c π' := by
      rcases chain hG hπ hπ' hval (hc π' hπ').2 with h | h
      · exact h
      · have h2 : (S.filter fun s => π' s = c π') ⊆ S.filter fun s => π s = c π := by
          intro s hs
          obtain ⟨hsS, hs⟩ := Finset.mem_filter.1 hs
          exact Finset.mem_filter.2 ⟨hsS, h s hsS hs⟩
        have h3 : sInf N ≤ (S.filter fun s => π' s = c π').card := Nat.sInf_le ⟨π', hπ', rfl⟩
        have h4 := Finset.eq_of_subset_of_card_le h2 (by rw [hcard]; exact h3)
        intro s hsS hs
        have : s ∈ S.filter fun s => π' s = c π' := by
          rw [h4]
          exact Finset.mem_filter.2 ⟨hsS, hs⟩
        exact (Finset.mem_filter.1 this).2
    exact (h1 _ (hR.subset (hG R hR hRne)) (hval R hR hRne hRi)).symm
  · push Not at h
    obtain ⟨s, hs⟩ := hS
    exact ⟨s, mem_core.2 ⟨hs, fun π hπ => absurd hπ (h π)⟩⟩

end Core

/-! ### The recursion of Section 4 -/

section Extend

variable {X : Type*} [DecidableEq X] {G G' : Finset X → X} {S T : Finset X}

theorem Coherent.congr (h : ∀ R, R ⊂ S → G R = G' R) {π : X → X} (hπ : Coherent G S π) :
    Coherent G' S π :=
  ⟨hπ.1, fun R R' hR hR' hne hne' hi => by
    rw [← h R hR, ← h R' hR']
    exact hπ.2 R R' hR hR' hne hne' hi⟩

theorem core_congr (h : ∀ R, R ⊂ S → G R = G' R) : core G S = core G' S := by
  ext s
  rw [mem_core, mem_core]
  refine and_congr_right fun _ => ⟨fun hs π hπ R hR hne hi => ?_, fun hs π hπ R hR hne hi => ?_⟩
  · rw [← h R hR]
    exact hs π (hπ.congr fun R hR => (h R hR).symm) R hR hne hi
  · rw [h R hR]
    exact hs π (hπ.congr h) R hR hne hi

/-- The extension of `g` from the sets with at most `n` points to all finite sets: `F` chooses a
point from the core. -/
noncomputable def extend [Nonempty X] (n : ℕ) (g F : Finset X → X) : Finset X → X :=
  Finset.strongInduction fun S ih => if S.card ≤ n then g S else
    F (core (fun R => if h : R ⊂ S then ih R h else Classical.arbitrary X) S)

theorem extend_eq [Nonempty X] (n : ℕ) (g F : Finset X → X) (S : Finset X) :
    extend n g F S = if S.card ≤ n then g S else F (core (extend n g F) S) := by
  rw [extend, Finset.strongInduction_eq]
  split_ifs
  · rfl
  · congr 1
    refine core_congr fun R hR => ?_
    rw [dite_eq_left hR]

/-- A bijection that respects `G` on the proper parts maps the core into the core. -/
theorem mem_core_of_iso (b c : X → X) (hb : ∀ s ∈ S, b s ∈ T) (hc : ∀ t ∈ T, c t ∈ S)
    (hcb : ∀ s ∈ S, c (b s) = s) (hbc : ∀ t ∈ T, b (c t) = t)
    (hiso : ∀ R : Finset X, R ⊂ S → R.Nonempty → b (G R) = G (R.image b)) {s : X}
    (hs : s ∈ core G S) : b s ∈ core G T := by
  obtain ⟨hsS, hs⟩ := mem_core.1 hs
  refine mem_core.2 ⟨hb s hsS, fun π hπ R hR hne hi => ?_⟩
  -- pull back
  have back : ∀ R : Finset X, R ⊂ T → R.image c ⊂ S ∧ (R.image c).image b = R := by
    intro R hR
    have h1 : (R.image c).image b = R := by
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [hbc u (hR.subset hu)]
        exact hu
      · intro ht
        exact ⟨c t, ⟨t, ht, rfl⟩, hbc t (hR.subset ht)⟩
    refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩, h1⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      exact hc t (hR.subset ht)
    · rw [h] at h1
      refine hR.not_subset fun t ht => ?_
      rw [← h1]
      exact Finset.mem_image.2 ⟨c t, hc t ht, hbc t ht⟩
  have val : ∀ R : Finset X, R ⊂ T → R.Nonempty → G R = b (G (R.image c)) := by
    intro R hR hne
    obtain ⟨h1, h2⟩ := back R hR
    rw [hiso _ h1 (hne.image c), h2]
  have img : ∀ R : Finset X, R ⊂ T → (R.image c).image (π ∘ b) = R.image π := by
    intro R hR
    rw [← Finset.image_image, (back R hR).2]
  have hST : S.image (π ∘ b) = T.image π := by
    rw [← Finset.image_image]
    congr 1
    ext t
    rw [Finset.mem_image]
    exact ⟨fun ⟨s, hs, h⟩ => h ▸ hb s hs, fun ht => ⟨c t, hc t ht, hbc t ht⟩⟩
  have hcoh : Coherent G S (π ∘ b) := by
    obtain ⟨⟨x, hx, y, hy, hxy, hπxy⟩, hπ⟩ := hπ
    refine ⟨⟨c x, hc x hx, c y, hc y hy, fun h => hxy ?_, ?_⟩, ?_⟩
    · rw [← hbc x hx, ← hbc y hy, h]
    · simp only [Function.comp, hbc x hx, hbc y hy, hπxy]
    · intro R R' hR hR' hne hne' hi
      have ss : ∀ R : Finset X, R ⊂ S → R.image b ⊂ T := by
        intro R hR
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
          exact hb r (hR.subset hr)
        · refine hR.not_subset fun s hs => ?_
          have h1 : b s ∈ R.image b := h ▸ hb s hs
          obtain ⟨r, hr, hrs⟩ := Finset.mem_image.1 h1
          rw [← hcb s hs, ← hrs, hcb r (hR.subset hr)]
          exact hr
      simp only [Function.comp]
      rw [hiso R hR hne, hiso R' hR' hne']
      refine hπ _ _ (ss R hR) (ss R' hR') (hne.image b) (hne'.image b) ?_
      rw [Finset.image_image, Finset.image_image]
      exact hi
  rw [val R hR hne]
  exact hs (π ∘ b) hcoh _ (back R hR).1 (hne.image c) (by rw [img R hR, hi, hST])

end Extend

/-! ### Neighbourhoods in the hyperspace -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-! ### Lemma 2: from the primes to all `n` -/

/-- Neighbourhoods of the points of `S` on which the choices from the parts of `S` are stable. -/
theorem exists_nbhds [T2Space X] {f : Finset X → X} (G : Finset X → Prop)
    (C : Finset X → Finset X → Prop)
    (hf : ∀ R, G R → f R ∈ R)
    (hcont : ∀ R : Finset X, G R → ∀ O : Set X, IsOpen O → f R ∈ O →
      ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧
        ∀ R' : Finset X, C R R' → Close W R R' → f R' ∈ O)
    (hG : ∀ R R' : Finset X, G R → C R R' → f R' ∈ R')
    (S : Finset X) {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U) :
    ∃ V : X → Set X, (∀ x, IsOpen (V x)) ∧ (∀ x ∈ S, x ∈ V x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ a, a ∈ V x → a ∈ V y → x = y) ∧ V z ⊆ U ∧
      ∀ R ⊆ S, G R → ∀ R' : Finset X, C R R' → Close V R R' → f R' ∈ V (f R) := by
  classical
  obtain ⟨U₀, hU₀, hdisj⟩ := S.finite_toSet.t2_separation
  let V' : X → Set X := fun x => U₀ x ∩ if x = z then U else univ
  have hV'o : ∀ x, IsOpen (V' x) := by
    intro x
    refine (hU₀ x).2.inter ?_
    split_ifs
    · exact hU
    · exact isOpen_univ
  have hV'm : ∀ x, x ∈ V' x := by
    intro x
    refine ⟨(hU₀ x).1, ?_⟩
    split_ifs with hx
    · rw [hx]
      exact hz
    · trivial
  have hW : ∀ R : Finset X, ∃ W : X → Set X, G R → (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧
      ∀ R' : Finset X, C R R' → Close W R R' → f R' ∈ V' (f R) := by
    intro R
    by_cases hR : G R
    · obtain ⟨W, hW⟩ := hcont R hR (V' (f R)) (hV'o _) (hV'm _)
      exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ => univ, fun h => absurd h hR⟩
  choose W hW using hW
  let V : X → Set X := fun x => V' x ∩ ⋂ R ∈ S.powerset.filter (fun R => G R ∧ x ∈ R), W R x
  have hdis : ∀ x ∈ S, ∀ y ∈ S, ∀ a, a ∈ V x → a ∈ V y → x = y := by
    intro x hx y hy a hax hay
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hx hy hne) hax.1.1 hay.1.1
  refine ⟨V, fun x => ?_, fun x _ => ?_, hdis, fun a ha => ?_, fun R hR hGR R' hc hR' => ?_⟩
  · refine (hV'o x).inter (isOpen_biInter_finset fun R hR => ?_)
    exact (hW R (Finset.mem_filter.1 hR).2.1).1 x
  · refine ⟨hV'm x, mem_iInter₂.2 fun R hR => ?_⟩
    exact (hW R (Finset.mem_filter.1 hR).2.1).2.1 x (Finset.mem_filter.1 hR).2.2
  · have := ha.1.2
    rwa [ite_eq_left rfl] at this
  · have hsub : ∀ x ∈ R, V x ⊆ W R x := fun x hx a ha =>
      mem_iInter₂.1 ha.2 R (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hR, hGR, hx⟩)
    have h1 : f R' ∈ V' (f R) := by
      refine (hW R hGR).2.2 R' hc ⟨fun a ha => ?_, fun x hx => ?_⟩
      · obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hR'.1 ha)
        exact mem_iUnion₂.2 ⟨x, hx, hsub x hx hax⟩
      · obtain ⟨a, ha, hax⟩ := hR'.2 x hx
        exact ⟨a, ha, hsub x hx hax⟩
    obtain ⟨x, hx, hfx⟩ := mem_iUnion₂.1 (hR'.1 (Finset.mem_coe.2 (hG R R' hGR hc)))
    have h2 : x = f R := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj (hR hx) (hR (hf R hGR)) hne) hfx.1.1 h1.1
    rwa [h2] at hfx

/-- `k` describes the choices `f` from the sets `e '' Q` with a prime number of points. -/
def IsCode (f : Finset X → X) {n : ℕ} (e : Fin n ↪ X) (k : Finset (Fin n) → Fin n) : Prop :=
  ∀ Q : Finset (Fin n), Q.card.Prime → k Q ∈ Q ∧ e (k Q) = f (Q.map e)

omit [TopologicalSpace X] in
theorem exists_code {f : Finset X → X} (hf : ∀ R : Finset X, R.card.Prime → f R ∈ R) {n : ℕ}
    (hn : 0 < n) (e : Fin n ↪ X) : ∃ k, IsCode f e k := by
  have h : ∀ Q : Finset (Fin n), ∃ i, Q.card.Prime → i ∈ Q ∧ e i = f (Q.map e) := by
    intro Q
    by_cases hQ : Q.card.Prime
    · obtain ⟨i, hi, h⟩ := Finset.mem_map.1 (hf (Q.map e) (by rwa [Finset.card_map]))
      exact ⟨i, fun _ => ⟨hi, h⟩⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hQ⟩
  choose k hk using h
  exact ⟨k, hk⟩

omit [TopologicalSpace X] in
/-- A numbering of a finite set is determined by its code. -/
theorem code_unique {f : Finset X → X} {n : ℕ} {e e' : Fin n ↪ X} {k : Finset (Fin n) → Fin n}
    (h : IsCode f e k) (h' : IsCode f e' k) (hr : Set.range e = Set.range e') : e = e' := by
  have h1 : ∀ i, ∃ j, e' j = e i := fun i => by
    have : e i ∈ Set.range e' := hr ▸ ⟨i, rfl⟩
    exact this
  choose σ hσ using h1
  have hinj : Function.Injective σ := fun i j hij => e.injective (by rw [← hσ i, ← hσ j, hij])
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  have hg : g = 1 := by
    refine rigid k (fun Q hQ => (h Q hQ).1) g fun Q hQ => e'.injective ?_
    have hmap : (Q.map g.toEmbedding).map e' = Q.map e := by
      rw [Finset.map_map]
      congr 1
      exact Function.Embedding.ext fun i => hσ i
    rw [(h' _ (by rwa [Finset.card_map])).2, hmap, ← (h Q hQ).2]
    exact (hσ _).symm
  refine Function.Embedding.ext fun i => ?_
  have : σ i = i := by
    have := congrArg (fun g : Equiv.Perm (Fin n) => g i) hg
    exact this
  rw [← hσ i, this]

/-- If `[X]ᵖ` has a continuous selection for every prime `p ≤ n`, then so has `[X]ⁿ`. -/
theorem hasSelection_exact [T2Space X] {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ≤ n → HasSelection (exactFamily X p)) :
    HasSelection (exactFamily X n) := by
  classical
  have hX : Nonempty X := ⟨(h 2 Nat.prime_two hn).choose ∅⟩
  choose! g hg using h
  let f : Finset X → X := fun R => if R.card.Prime ∧ R.card ≤ n then g R.card R else
    if h : R.Nonempty then h.choose else hX.some
  have hfg : ∀ R : Finset X, R.card.Prime ∧ R.card ≤ n → f R = g R.card R :=
    fun R hR => ite_eq_left hR
  have hf : ∀ R : Finset X, R.card.Prime → f R ∈ R := by
    intro R hR
    by_cases hRn : R.card ≤ n
    · rw [hfg R ⟨hR, hRn⟩]
      exact (hg _ hR hRn).2 (R : Set X) (Set.encard_coe_eq_coe_finsetCard R)
    · have hne : R.Nonempty := Finset.card_pos.1 hR.pos
      have hneg : ¬(R.card.Prime ∧ R.card ≤ n) := fun h => hRn h.2
      simp only [f, ite_eq_right hneg, dite_eq_left hne]
      exact hne.choose_spec
  have hcont : ∀ R : Finset X, R.card.Prime ∧ R.card ≤ n → ∀ O : Set X, IsOpen O → f R ∈ O →
      ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧
        ∀ R' : Finset X, R'.card = R.card → Close W R R' → f R' ∈ O := by
    intro R hR O hO hfO
    rw [hfg R hR] at hfO
    have h3 : (R : Set X) ∈ exactFamily X R.card := Set.encard_coe_eq_coe_finsetCard R
    have h4 := ((hg _ hR.1 hR.2).1 _ h3).preimage_mem_nhdsWithin (hO.mem_nhds hfO)
    obtain ⟨O', hO', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h4
    obtain ⟨W, hW1, hW2, hW3⟩ := exists_close hO'
    refine ⟨W, hW1, hW2, fun R' hc hR' => ?_⟩
    rw [hfg R' (by rw [hc]; exact hR), hc]
    exact hsub ⟨hW3 _ hR', (Set.encard_coe_eq_coe_finsetCard R').trans (by rw [hc])⟩
  have hn0 : 0 < n := by omega
  -- all codes of a set, and one code that depends only on this set of codes
  let K : Set X → Set (Finset (Fin n) → Fin n) := fun A =>
    {k | ∃ e : Fin n ↪ X, Set.range e = A ∧ IsCode f e k}
  let κ : Set (Finset (Fin n) → Fin n) → (Finset (Fin n) → Fin n) := fun s =>
    if h : s.Nonempty then h.choose else fun _ => ⟨0, hn0⟩
  have hκ : ∀ s, s.Nonempty → κ s ∈ s := by
    intro s hs
    simp only [κ, dite_eq_left hs]
    exact hs.choose_spec
  have hrange : ∀ e : Fin n ↪ X, (Set.range e).encard = n := by
    intro e
    rw [← Set.image_univ, e.injective.encard_image, Set.encard_univ]
    simp
  have hnum : ∀ A, ∃ e : Fin n → X, A ∈ exactFamily X n →
      ∃ e' : Fin n ↪ X, ⇑e' = e ∧ Set.range e' = A ∧ IsCode f e' (κ (K A)) := by
    intro A
    by_cases hA : A ∈ exactFamily X n
    · obtain ⟨S, rfl⟩ := (Set.finite_of_encard_eq_coe hA).exists_finset_coe
      have hS : S.card = n := by
        have h1 := (Set.encard_coe_eq_coe_finsetCard S).symm.trans hA
        exact_mod_cast h1
      let e : Fin n ↪ X := (S.equivFinOfCardEq hS).symm.toEmbedding.trans
        (Function.Embedding.subtype _)
      have he : Set.range e = S := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact ((S.equivFinOfCardEq hS).symm i).2
        · intro hx
          exact ⟨S.equivFinOfCardEq hS ⟨x, hx⟩, by simp [e]⟩
      obtain ⟨k, hk⟩ := exists_code hf hn0 e
      obtain ⟨e', h1, h2⟩ := hκ (K S) ⟨k, e, he, hk⟩
      exact ⟨e', fun _ => ⟨e', rfl, h1, h2⟩⟩
    · exact ⟨fun _ => hX.some, fun h => absurd h hA⟩
  choose num hnum using hnum
  refine ⟨fun A => num A ⟨0, hn0⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨e, he, her, hec⟩ := hnum A hA
    rw [ContinuousWithinAt, tendsto_nhds]
    intro U hU hAU
    change num A ⟨0, hn0⟩ ∈ U at hAU
    rw [← he] at hAU
    let S : Finset X := Finset.univ.map e
    have hSA : (S : Set X) = A := by simp [S, her]
    obtain ⟨V, hVo, hVm, hVd, hVU, hVf⟩ := exists_nbhds (fun R => R.card.Prime ∧ R.card ≤ n)
      (fun R R' => R'.card = R.card) (fun R hR => hf R hR.1) hcont
      (fun R R' hR hc => hf R' (by rw [hc]; exact hR.1)) S hU hAU
    have hev := eventually_close hVo hVm
    rw [hSA] at hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with A' hA'V hA'
    have hb : ∀ x, ∃ y, x ∈ S → y ∈ A' ∧ y ∈ V x := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨y, hy, hyx⟩ := hA'V.2 x hx
        exact ⟨y, fun _ => ⟨hy, hyx⟩⟩
      · exact ⟨x, fun h => absurd h hx⟩
    choose b hb using hb
    have hbinj : ∀ x ∈ S, ∀ y ∈ S, b x = b y → x = y := fun x hx y hy hxy =>
      hVd x hx y hy (b x) (hb x hx).2 (by rw [hxy]; exact (hb y hy).2)
    -- a numbering of `A` gives a numbering of `A'` with the same codes
    have htr : ∀ e₁ : Fin n ↪ X, Set.range e₁ = A → ∃ e₂ : Fin n ↪ X, (∀ i, e₂ i = b (e₁ i)) ∧
        Set.range e₂ = A' ∧ ∀ k, IsCode f e₁ k → IsCode f e₂ k := by
      intro e₁ h1
      have hS1 : ∀ i, e₁ i ∈ S := fun i => by
        rw [← Finset.mem_coe, hSA, ← h1]
        exact ⟨i, rfl⟩
      let e₂ : Fin n ↪ X := ⟨fun i => b (e₁ i), fun i j hij =>
        e₁.injective (hbinj _ (hS1 i) _ (hS1 j) hij)⟩
      refine ⟨e₂, fun _ => rfl, ?_, ?_⟩
      · have h2 : Set.range e₂ ⊆ A' := by
          rintro _ ⟨i, rfl⟩
          exact (hb _ (hS1 i)).1
        refine Set.Finite.eq_of_subset_of_encard_le (Set.finite_range e₂) h2 ?_
        rw [hrange e₂]
        exact le_of_eq hA'
      · intro k hk Q hQ
        refine ⟨(hk Q hQ).1, ?_⟩
        have h3 : Q.map e₁ ⊆ S := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
          exact hS1 i
        have h4 : f (Q.map e₂) ∈ V (f (Q.map e₁)) := by
          have hQn : Q.card ≤ n := by simpa using Finset.card_le_univ Q
          refine hVf _ h3 (by rw [Finset.card_map]; exact ⟨hQ, hQn⟩) _
            (by rw [Finset.card_map, Finset.card_map])
            ⟨fun y hy => ?_, fun x hx => ?_⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
            exact mem_iUnion₂.2 ⟨e₁ i, Finset.mem_map_of_mem e₁ hi, (hb _ (hS1 i)).2⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
            exact ⟨e₂ i, Finset.mem_coe.2 (Finset.mem_map_of_mem e₂ hi), (hb _ (hS1 i)).2⟩
        obtain ⟨j, hj, hj'⟩ := Finset.mem_map.1 (hf (Q.map e₂) (by rwa [Finset.card_map]))
        have h5 : e₁ j = e₁ (k Q) := by
          refine hVd _ (hS1 j) _ (hS1 _) (e₂ j) (hb _ (hS1 j)).2 ?_
          rw [(hk Q hQ).2, hj']
          exact h4
        rw [← hj', e₁.injective h5]
    have hKK : K A = K A' := by
      ext k
      constructor
      · rintro ⟨e₁, h1, h2⟩
        obtain ⟨e₂, -, h3, h4⟩ := htr e₁ h1
        exact ⟨e₂, h3, h4 k h2⟩
      · rintro ⟨e₂, h1, h2⟩
        obtain ⟨e₃, h3, h3', -⟩ := htr e her
        have h5 : ∀ i, ∃ j, e₃ j = e₂ i := fun i => by
          have : e₂ i ∈ Set.range e₃ := by
            rw [h3', ← h1]
            exact ⟨i, rfl⟩
          exact this
        choose σ hσ using h5
        let e₁ : Fin n ↪ X := ⟨fun i => e (σ i), fun i j hij =>
          e₂.injective (by rw [← hσ i, ← hσ j, e.injective hij])⟩
        have hr1 : Set.range e₁ = A := by
          have h6 : Set.range e₁ ⊆ A := by
            rintro _ ⟨i, rfl⟩
            rw [← her]
            exact ⟨σ i, rfl⟩
          refine Set.Finite.eq_of_subset_of_encard_le (Set.finite_range e₁) h6 ?_
          rw [hrange e₁]
          exact le_of_eq hA
        obtain ⟨e₄, h4, -, h4'⟩ := htr e₁ hr1
        have h7 : e₄ = e₂ := by
          refine Function.Embedding.ext fun i => ?_
          rw [h4 i, ← hσ i, h3]
          rfl
        obtain ⟨k₁, hk₁⟩ := exists_code hf hn0 e₁
        refine ⟨e₁, hr1, fun Q hQ => ?_⟩
        have h8 := h4' k₁ hk₁ Q hQ
        rw [h7] at h8
        have h9 : k Q = k₁ Q := e₂.injective ((h2 Q hQ).2.trans h8.2.symm)
        rw [h9]
        exact hk₁ Q hQ
    obtain ⟨e', he', her', hec'⟩ := hnum A' hA'
    obtain ⟨e₂, h1, h2, h3⟩ := htr e her
    have h4 : e₂ = e' := code_unique (h3 _ hec) (by rw [hKK]; exact hec') (h2.trans her'.symm)
    change num A' ⟨0, hn0⟩ ∈ U
    rw [← he', ← h4, h1]
    exact hVU (hb _ (Finset.mem_map_of_mem e (Finset.mem_univ _))).2
  · intro A hA
    obtain ⟨e, he, her, -⟩ := hnum A hA
    change num A ⟨0, hn0⟩ ∈ A
    rw [← he, ← her]
    exact ⟨_, rfl⟩

/-! ### The extension (Section 4) -/

/-- The extension for all `m ≤ ∞` at once: Step 1 is `hthin`, the claim of Step 2 is `claim`. -/
theorem extension [T2Space X] {n : ℕ} {m : ℕ∞} {g : Set X → X}
    (hg : IsSelection (finiteFamily X n) g)
    (h : ∀ p : ℕ, p.Prime → n < p → (p : ℕ∞) ≤ m → HasSelection (exactFamily X p)) :
    ∃ G : Set X → X, IsSelection {s | s.Nonempty ∧ s.Finite ∧ s.encard ≤ m} G ∧
      ∀ s ∈ finiteFamily X n, G s = g s := by
  classical
  have hX : Nonempty X := ⟨g ∅⟩
  have hall : ∀ k : ℕ, 2 ≤ k → (k : ℕ∞) ≤ m → HasSelection (exactFamily X k) := by
    intro k hk hkm
    refine hasSelection_exact hk fun p hp hpk => ?_
    by_cases hpn : p ≤ n
    · have hsub : exactFamily X p ⊆ finiteFamily X n := fun A hA => by
        refine ⟨?_, ?_⟩
        · rw [← Set.encard_ne_zero, show A.encard = p from hA]
          exact_mod_cast hp.ne_zero
        · rw [show A.encard = p from hA]
          exact_mod_cast hpn
      exact ⟨g, hg.1.mono hsub, fun A hA => hg.2 A (hsub hA)⟩
    · exact h p hp (not_le.1 hpn) (le_trans (by exact_mod_cast hpk) hkm)
  choose! φ hφ using hall
  -- `F` chooses a point from every finite set, continuously on sets of the same size
  obtain ⟨F, hFφ, hF⟩ : ∃ F : Finset X → X,
      (∀ R : Finset X, 2 ≤ R.card ∧ (R.card : ℕ∞) ≤ m → F R = φ R.card R) ∧
      ∀ R : Finset X, R.Nonempty → F R ∈ R := by
    refine ⟨fun R => if 2 ≤ R.card ∧ (R.card : ℕ∞) ≤ m then φ R.card R else
      if h' : R.Nonempty then h'.choose else hX.some, fun R hR => ite_eq_left hR, fun R hR => ?_⟩
    by_cases h2 : 2 ≤ R.card ∧ (R.card : ℕ∞) ≤ m
    · simp only [ite_eq_left h2]
      exact (hφ _ h2.1 h2.2).2 (R : Set X) (Set.encard_coe_eq_coe_finsetCard R)
    · simp only [ite_eq_right h2, dite_eq_left hR]
      exact hR.choose_spec
  have hFcont : ∀ R : Finset X, R.Nonempty → (R.card : ℕ∞) ≤ m → ∀ O : Set X, IsOpen O →
      F R ∈ O → ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧
        ∀ R' : Finset X, R'.card = R.card → Close W R R' → F R' ∈ O := by
    intro R hR hRm O hO hfO
    by_cases h2 : 2 ≤ R.card
    · have h3 : (R : Set X) ∈ exactFamily X R.card := Set.encard_coe_eq_coe_finsetCard R
      rw [hFφ R ⟨h2, hRm⟩] at hfO
      have h4 := ((hφ _ h2 hRm).1 _ h3).preimage_mem_nhdsWithin (hO.mem_nhds hfO)
      obtain ⟨O', hO', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h4
      obtain ⟨W, hW1, hW2, hW3⟩ := exists_close hO'
      refine ⟨W, hW1, hW2, fun R' hc hR' => ?_⟩
      rw [hFφ R' (by rw [hc]; exact ⟨h2, hRm⟩), hc]
      exact hsub ⟨hW3 _ hR', (Set.encard_coe_eq_coe_finsetCard R').trans (by rw [hc])⟩
    · refine ⟨fun _ => O, fun _ => hO, fun x hx => ?_, fun R' hc hR' => ?_⟩
      · rw [Finset.card_le_one.1 (by omega) x hx _ (hF R hR)]
        exact hfO
      · have hne : R'.Nonempty := by
          rw [← Finset.card_pos, hc]
          exact hR.card_pos
        obtain ⟨x, _, hx⟩ := mem_iUnion₂.1 (hR'.1 (Finset.mem_coe.2 (hF R' hne)))
        exact hx
  -- the extension
  let G : Finset X → X := extend n (fun S => g S) F
  have hGsmall : ∀ S : Finset X, S.card ≤ n → G S = g S := fun S hS =>
    (extend_eq n _ F S).trans (ite_eq_left hS)
  have hGbig : ∀ S : Finset X, n < S.card → G S = F (core G S) := fun S hS =>
    (extend_eq n _ F S).trans (ite_eq_right (by omega))
  have hfam : ∀ S : Finset X, S.Nonempty → S.card ≤ n → (S : Set X) ∈ finiteFamily X n :=
    fun S hS hSn => ⟨hS, by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hSn⟩
  have hG : ∀ S : Finset X, S.Nonempty → G S ∈ S := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases hSn : S.card ≤ n
      · rw [hGsmall S hSn]
        exact hg.2 (S : Set X) (hfam S hS hSn)
      · rw [hGbig S (by omega)]
        exact core_subset (hF _ (core_nonempty (fun R hR hne => ih R hR hne) hS))
  have hGcore : ∀ S : Finset X, n < S.card → G S ∈ core G S := by
    intro S hS
    rw [hGbig S hS]
    exact hF _ (core_nonempty (fun R _ hne => hG R hne) (Finset.card_pos.1 (by omega)))
  -- continuity on sets of the same size
  have hthin : ∀ k : ℕ, (k : ℕ∞) ≤ m → ∀ R : Finset X, R.card = k → R.Nonempty →
      ∀ O : Set X, IsOpen O → G R ∈ O → ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧
        (∀ x ∈ R, x ∈ W x) ∧ ∀ R' : Finset X, (R'.Nonempty ∧
          (R'.card = R.card ∨ (R'.card ≤ n ∧ R.card ≤ n))) → Close W R R' → G R' ∈ O := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkm R hRk hR O hO hGO
      by_cases hRn : R.card ≤ n
      · rw [hGsmall R hRn] at hGO
        have h4 := (hg.1 _ (hfam R hR hRn)).preimage_mem_nhdsWithin (hO.mem_nhds hGO)
        obtain ⟨O', hO', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h4
        obtain ⟨W, hW1, hW2, hW3⟩ := exists_close hO'
        refine ⟨W, hW1, hW2, fun R' hc hR' => ?_⟩
        have hR'n : R'.card ≤ n := by
          rcases hc.2 with h | h
          · omega
          · exact h.1
        rw [hGsmall R' hR'n]
        exact hsub ⟨hW3 _ hR', hfam R' hc.1 hR'n⟩
      · obtain ⟨V, hVo, hVm, hVd, -, hVf⟩ := exists_nbhds (f := G)
          (fun Q => Q ⊂ R ∧ Q.Nonempty) (fun Q Q' => Q'.card = Q.card)
          (fun Q hQ => hG Q hQ.2)
          (fun Q hQ O hO hGO => by
            have hlt := Finset.card_lt_card hQ.1
            obtain ⟨W, h1, h2, h3⟩ := ih Q.card (by omega)
              (le_trans (by exact_mod_cast (by omega : Q.card ≤ k)) hkm) Q rfl hQ.2 O hO hGO
            refine ⟨W, h1, h2, fun Q' hc hQ' => h3 Q' ⟨?_, Or.inl hc⟩ hQ'⟩
            rw [← Finset.card_pos, hc]
            exact hQ.2.card_pos)
          (fun Q Q' hQ hc => hG Q' (by
            rw [← Finset.card_pos, hc]
            exact hQ.2.card_pos)) R isOpen_univ (mem_univ (G R))
        have hcne := core_nonempty (S := R) (fun Q _ hne => hG Q hne) hR
        rw [hGbig R (by omega)] at hGO
        obtain ⟨W₂, hW1, hW2, hW3⟩ := hFcont (core G R) hcne
          (le_trans (by exact_mod_cast (hRk ▸ Finset.card_le_card core_subset :
            (core G R).card ≤ k)) hkm) O hO hGO
        refine ⟨fun x => V x ∩ if x ∈ core G R then W₂ x else univ, fun x => ?_, fun x hx => ?_,
          fun R' hc hR' => ?_⟩
        · refine (hVo x).inter ?_
          split_ifs
          · exact hW1 x
          · exact isOpen_univ
        · refine ⟨hVm x hx, ?_⟩
          split_ifs with hxc
          · exact hW2 x hxc
          · trivial
        · have hcard : R'.card = R.card := by
            rcases hc.2 with h | h
            · exact h
            · exact absurd h.2 hRn
          -- the bijection between `R` and `R'`
          have hb : ∀ x, ∃ y, x ∈ R → y ∈ R' ∧ y ∈ V x ∧ (x ∈ core G R → y ∈ W₂ x) := by
            intro x
            by_cases hx : x ∈ R
            · obtain ⟨y, hy, hyV, hyW⟩ := hR'.2 x hx
              refine ⟨y, fun _ => ⟨hy, hyV, fun hxc => ?_⟩⟩
              rwa [ite_eq_left hxc] at hyW
            · exact ⟨x, fun h => absurd h hx⟩
          choose b hb using hb
          have hbinj : ∀ x ∈ R, ∀ y ∈ R, b x = b y → x = y := fun x hx y hy hxy =>
            hVd x hx y hy (b x) (hb x hx).2.1 (by rw [hxy]; exact (hb y hy).2.1)
          have himg : R.image b = R' := by
            refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
              exact (hb x hx).1
            · rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hbinj x hx y hy hxy), hcard]
          have hcinv : ∀ y, ∃ x, y ∈ R' → x ∈ R ∧ b x = y := by
            intro y
            by_cases hy : y ∈ R'
            · rw [← himg] at hy
              obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
              exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
            · exact ⟨y, fun h => absurd h hy⟩
          choose c hc' using hcinv
          have hcb : ∀ x ∈ R, c (b x) = x := fun x hx =>
            hbinj _ (hc' _ (hb x hx).1).1 _ hx (hc' _ (hb x hx).1).2
          have iso : ∀ Q : Finset X, Q ⊂ R → Q.Nonempty → b (G Q) = G (Q.image b) := by
            intro Q hQ hne
            have h1 : G (Q.image b) ∈ V (G Q) := by
              refine hVf Q hQ.subset ⟨hQ, hne⟩ _ (Finset.card_image_of_injOn fun x hx y hy hxy =>
                hbinj x (hQ.subset hx) y (hQ.subset hy) hxy) ⟨fun y hy => ?_, fun x hx => ?_⟩
              · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
                exact mem_iUnion₂.2 ⟨x, hx, (hb x (hQ.subset hx)).2.1⟩
              · exact ⟨b x, Finset.mem_coe.2 (Finset.mem_image_of_mem b hx),
                  (hb x (hQ.subset hx)).2.1⟩
            obtain ⟨x, hx, hxG⟩ := Finset.mem_image.1 (hG _ (hne.image b))
            have h2 : x = G Q := hVd x (hQ.subset hx) _ (hQ.subset (hG Q hne)) (b x)
              (hb x (hQ.subset hx)).2.1 (by rw [hxG]; exact h1)
            rw [← hxG, h2]
          have iso' : ∀ Q : Finset X, Q ⊂ R' → Q.Nonempty → c (G Q) = G (Q.image c) := by
            intro Q hQ hne
            have h1 : (Q.image c).image b = Q := by
              ext y
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                rw [(hc' u (hQ.subset hu)).2]
                exact hu
              · exact fun hy => ⟨c y, ⟨y, hy, rfl⟩, (hc' y (hQ.subset hy)).2⟩
            have h2 : Q.image c ⊂ R := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
                exact (hc' y (hQ.subset hy)).1
              · rw [h, himg] at h1
                exact hQ.ne h1.symm
            have h3 := iso _ h2 (hne.image c)
            rw [h1] at h3
            rw [← h3, hcb _ (h2.subset (hG _ (hne.image c)))]
          have hcore : core G R' = (core G R).image b := by
            ext y
            rw [Finset.mem_image]
            constructor
            · intro hy
              have hyR := core_subset hy
              exact ⟨c y, mem_core_of_iso c b (fun t ht => (hc' t ht).1) (fun x hx => (hb x hx).1)
                (fun t ht => (hc' t ht).2) hcb iso' hy, (hc' y hyR).2⟩
            · rintro ⟨x, hx, rfl⟩
              exact mem_core_of_iso b c (fun x hx => (hb x hx).1) (fun t ht => (hc' t ht).1) hcb
                (fun t ht => (hc' t ht).2) iso hx
          rw [hGbig R' (by omega), hcore]
          refine hW3 _ (Finset.card_image_of_injOn fun x hx y hy hxy =>
            hbinj x (core_subset hx) y (core_subset hy) hxy) ⟨fun y hy => ?_, fun x hx => ?_⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
            exact mem_iUnion₂.2 ⟨x, hx, (hb x (core_subset hx)).2.2 hx⟩
          · exact ⟨b x, Finset.mem_coe.2 (Finset.mem_image_of_mem b hx),
              (hb x (core_subset hx)).2.2 hx⟩
  -- continuity
  refine ⟨fun A => if hA : A.Finite then G hA.toFinset else hX.some, ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    obtain ⟨S, rfl⟩ := hA.2.1.exists_finset_coe
    have hS : S.Nonempty := hA.1
    have hSm : (S.card : ℕ∞) ≤ m := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact hA.2.2
    rw [ContinuousWithinAt, tendsto_nhds]
    intro U hU hSU
    simp only [S.finite_toSet, dite_eq_left, Finset.finite_toSet_toFinset] at hSU
    obtain ⟨V, hVo, hVm, hVd, hVU, hVf⟩ := exists_nbhds (f := G)
      (fun Q => Q.Nonempty ∧ (Q.card : ℕ∞) ≤ m)
      (fun Q Q' => Q'.Nonempty ∧ (Q'.card = Q.card ∨ (Q'.card ≤ n ∧ Q.card ≤ n)))
      (fun Q hQ => hG Q hQ.1) (fun Q hQ O hO hGO => hthin _ hQ.2 Q rfl hQ.1 O hO hGO)
      (fun Q Q' _ hc => hG Q' hc.1) S hU hSU
    have claim : ∀ S' : Finset X, ∀ R ⊆ S, R.Nonempty → Close V R S' → G S' ∈ V (G R) := by
      intro S'
      induction S' using Finset.strongInduction with
      | H S' ih =>
        intro R hR hRne hRS'
        have hS'ne : S'.Nonempty := by
          obtain ⟨x, hx⟩ := hRne
          obtain ⟨y, hy, -⟩ := hRS'.2 x hx
          exact ⟨y, hy⟩
        by_cases hc : S'.card = R.card ∨ (S'.card ≤ n ∧ R.card ≤ n)
        · refine hVf R hR ⟨hRne, le_trans ?_ hSm⟩ S' ⟨hS'ne, hc⟩ hRS'
          exact_mod_cast Finset.card_le_card hR
        · have hπ : ∀ y, ∃ x, y ∈ S' → x ∈ R ∧ y ∈ V x := by
            intro y
            by_cases hy : y ∈ S'
            · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hRS'.1 (Finset.mem_coe.2 hy))
              exact ⟨x, fun _ => ⟨hx, hyx⟩⟩
            · exact ⟨y, fun h => absurd h hy⟩
          choose π hπ using hπ
          have huniq : ∀ y ∈ S', ∀ x ∈ S, y ∈ V x → π y = x := fun y hy x hx hyx =>
            hVd _ (hR (hπ y hy).1) _ hx y (hπ y hy).2 hyx
          have himg : S'.image π = R := by
            ext x
            rw [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact (hπ y hy).1
            · intro hx
              obtain ⟨y, hy, hyx⟩ := hRS'.2 x hx
              exact ⟨y, hy, huniq y hy x (hR hx) hyx⟩
          have hle : R.card ≤ S'.card := by
            rw [← himg]
            exact Finset.card_image_le
          have hsub : ∀ Q : Finset X, Q ⊂ S' → Q.Nonempty → π (G Q) = G (Q.image π) := by
            intro Q hQ hne
            have h1 : Q.image π ⊆ S := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
              exact hR (hπ y (hQ.subset hy)).1
            refine huniq _ (hQ.subset (hG Q hne)) _ (h1 (hG _ (hne.image π))) ?_
            refine ih Q hQ _ h1 (hne.image π) ⟨fun y hy => ?_, fun x hx => ?_⟩
            · exact mem_iUnion₂.2 ⟨π y, Finset.mem_image_of_mem π hy, (hπ y (hQ.subset hy)).2⟩
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
              exact ⟨y, hy, (hπ y (hQ.subset hy)).2⟩
          have hcoh : Coherent G S' π := by
            refine ⟨?_, fun Q Q' hQ hQ' hne hne' hi => by rw [hsub Q hQ hne, hsub Q' hQ' hne', hi]⟩
            obtain ⟨a, ha, b, hb, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
              (by omega : R.card < S'.card) (f := π) (fun y hy => (hπ y hy).1)
            exact ⟨a, ha, b, hb, hab, h⟩
          obtain ⟨-, ⟨Q, hQ, hQne, hQi⟩, -⟩ := hcoh.exists_value
          have h1 := (mem_core.1 (hGcore S' (by omega))).2 π hcoh Q hQ hQne hQi
          rw [hsub Q hQ hQne, hQi, himg] at h1
          rw [h1]
          exact (hπ _ (hG S' hS'ne)).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_close hVo hVm), self_mem_nhdsWithin]
      with A hAV hAF
    obtain ⟨S', rfl⟩ := hAF.2.1.exists_finset_coe
    simp only [Set.mem_preimage, S'.finite_toSet, dite_eq_left, Finset.finite_toSet_toFinset]
    exact hVU (claim S' S subset_rfl hS hAV)
  · intro A hA
    simp only [dite_eq_left hA.2.1]
    have := hG hA.2.1.toFinset (by simpa using hA.1)
    simpa using this
  · intro A hA
    have hAf : A.Finite := Set.finite_of_encard_le_coe hA.2
    obtain ⟨S, rfl⟩ := hAf.exists_finset_coe
    simp only [S.finite_toSet, dite_eq_left, Finset.finite_toSet_toFinset]
    refine hGsmall S ?_
    have := hA.2
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

omit [TopologicalSpace X] in
theorem exactFamily_subset {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    exactFamily X p ⊆ finiteFamily X n := fun A hA => by
  refine ⟨?_, ?_⟩
  · rw [← Set.encard_ne_zero, show A.encard = p from hA]
    exact_mod_cast hp.ne_zero
  · rw [show A.encard = p from hA]
    exact_mod_cast hpn

/-- **Theorem A.** A continuous selection `g` for the sets with at most `n` points extends to a
continuous selection for all nonempty finite sets if and only if the family of the `p`-point sets
has a continuous selection for every prime `p > n`. -/
theorem extends_iff [T2Space X] {n : ℕ} {g : Set X → X} (hg : IsSelection (finiteFamily X n) g) :
    (∃ G : Set X → X, IsSelection (finiteSets X) G ∧ ∀ s ∈ finiteFamily X n, G s = g s) ↔
      ∀ p : ℕ, p.Prime → n < p → HasSelection (exactFamily X p) := by
  constructor
  · rintro ⟨G, hG, -⟩ p hp -
    have hsub : exactFamily X p ⊆ finiteSets X := fun A hA =>
      ⟨(exactFamily_subset hp le_rfl hA).1, Set.finite_of_encard_eq_coe hA⟩
    exact ⟨G, hG.1.mono hsub, fun A hA => hG.2 A (hsub hA)⟩
  · intro h
    obtain ⟨G, hG, hGg⟩ := extension (m := ⊤) hg fun p hp hnp _ => h p hp hnp
    have hsub : finiteSets X ⊆ {s : Set X | s.Nonempty ∧ s.Finite ∧ s.encard ≤ ⊤} :=
      fun A hA => ⟨hA.1, hA.2, le_top⟩
    exact ⟨G, ⟨hG.1.mono hsub, fun A hA => hG.2 A (hsub hA)⟩, hGg⟩

/-- The same for the sets with at most `m` points. -/
theorem extends_finiteFamily_iff [T2Space X] {n m : ℕ} {g : Set X → X}
    (hg : IsSelection (finiteFamily X n) g) :
    (∃ G : Set X → X, IsSelection (finiteFamily X m) G ∧
      ∀ s ∈ finiteFamily X n, s ∈ finiteFamily X m → G s = g s) ↔
      ∀ p : ℕ, p.Prime → n < p → p ≤ m → HasSelection (exactFamily X p) := by
  constructor
  · rintro ⟨G, hG, -⟩ p hp - hpm
    have hsub := exactFamily_subset (X := X) hp hpm
    exact ⟨G, hG.1.mono hsub, fun A hA => hG.2 A (hsub hA)⟩
  · intro h
    obtain ⟨G, hG, hGg⟩ := extension (m := (m : ℕ∞)) hg fun p hp hnp hpm =>
      h p hp hnp (by exact_mod_cast hpm)
    have hsub : finiteFamily X m ⊆ {s : Set X | s.Nonempty ∧ s.Finite ∧ s.encard ≤ (m : ℕ∞)} :=
      fun A hA => ⟨hA.1, Set.finite_of_encard_le_coe hA.2, hA.2⟩
    exact ⟨G, ⟨hG.1.mono hsub, fun A hA => hG.2 A (hsub hA)⟩, fun s hs _ => hGg s hs⟩

/-- **Question 46.** If the family of the sets with at most `n + 1` points has a continuous
selection, then every continuous selection for the sets with at most `n` points extends to one for
the sets with at most `n + 1` points. -/
theorem question_46 [T2Space X] {n : ℕ} (h : HasSelection (finiteFamily X (n + 1)))
    {g : Set X → X} (hg : IsSelection (finiteFamily X n) g) :
    ∃ G : Set X → X, IsSelection (finiteFamily X (n + 1)) G ∧
      ∀ s ∈ finiteFamily X n, G s = g s := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨G, hG, hGg⟩ := (extends_finiteFamily_iff (m := n + 1) hg).2 fun p hp _ hpm =>
    ⟨φ, hφ.1.mono (exactFamily_subset hp hpm), fun A hA => hφ.2 A (exactFamily_subset hp hpm hA)⟩
  exact ⟨G, hG, fun s hs => hGg s hs ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.le_succ n)⟩⟩

/-- All nonempty finite sets have a continuous selection if and only if the `p`-point sets have one
for every prime `p`. -/
theorem hasSelection_finiteSets_iff [T2Space X] :
    HasSelection (finiteSets X) ↔ ∀ p : ℕ, p.Prime → HasSelection (exactFamily X p) := by
  constructor
  · rintro ⟨G, hG⟩ p hp
    have hsub : exactFamily X p ⊆ finiteSets X := fun A hA =>
      ⟨(exactFamily_subset hp le_rfl hA).1, Set.finite_of_encard_eq_coe hA⟩
    exact ⟨G, hG.1.mono hsub, fun A hA => hG.2 A (hsub hA)⟩
  · intro h
    obtain ⟨φ, hφ⟩ := h 2 Nat.prime_two
    have hg : IsSelection (finiteFamily X 0) φ := by
      have hemp : finiteFamily X 0 = ∅ := by
        ext A
        simp only [finiteFamily, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hA hA0
        exact hA.ne_empty (Set.encard_eq_zero.1 (le_antisymm (by simpa using hA0) zero_le))
      rw [hemp]
      exact ⟨continuousOn_empty _, fun A hA => absurd hA (Set.notMem_empty A)⟩
    obtain ⟨G, hG, -⟩ := (extends_iff hg).2 fun p hp _ => h p hp
    exact ⟨G, hG⟩

/-- **Question 50.** If `[X]ⁿ` has a continuous selection for every `n ≥ 2`, then the family of all
nonempty finite sets has one. -/
theorem question_50 [T2Space X] (h : ∀ n : ℕ, 2 ≤ n → HasSelection (exactFamily X n)) :
    HasSelection (finiteSets X) :=
  hasSelection_finiteSets_iff.2 fun p hp => h p hp.two_le

end Topology

end FiniteSets

#print axioms FiniteSets.extends_iff
#print axioms FiniteSets.extends_finiteFamily_iff
#print axioms FiniteSets.question_46
#print axioms FiniteSets.question_50
#print axioms FiniteSets.hasSelection_finiteSets_iff
