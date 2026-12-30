# Sharp Cache Cardinalities for Three Exhaustive Selector Contracts

Ilakkuvaselvi Manoharan | Independent Researcher | ORCID: 0009-0008-8073-5416

Technical note / review candidate · 30 December 2026

## Abstract

Two merged CSLib Frontier contributions establish that anchored selector residuals distinguish partial assignments even after injective variable renaming and signed-literal occurrence permutation, and that exhaustive selector closure gives at least 2^n cache keys when collisions are sound only on complete assignments. We derive three sharp cardinalities from these existing certified results: 2^n for complete-assignment-only collision soundness, 2^(n+1)-1 for all-state soundness and existential two-child closure, and 3^n for all-state soundness and universal two-child closure. Explicit matching caches show that none of the three bounds can be improved under its stated interface. An exact finite Python replay exercises all 3,280 partial states for n = 0,...,7. These are structural cache contracts, not lower bounds on arbitrary SAT algorithms, and they do not resolve P versus NP. The underlying two CSLib results are historical kernel-checked contributions; the sharp extensions in this note are analytic arguments with finite computational checks, not newly kernel-verified statements.

## 1. Source, definitions, and boundary of the result

Let S_n = {*,0,1}^n denote partial assignments to the n designated selectors, with * meaning unassigned. Let R(s) denote the residual of the anchored selector CNF from the public SelectorResidual module. If s_i = *, let s[i:=b] be the state obtained by assigning b in {0,1}. Let k be a function from CNF residuals to a key set K and C a finite set of cached keys.

We use the two source results in their actual scope. Proposition A (merged PR #17580 and the occurrence-renaming refinement in #17643): if R(s) and R(t) agree under an injective relabeling of variables and a permutation of their flattened signed occurrences, then s=t. In particular the residual map R is injective. Proposition B (merged #17643): under root membership and existential two-child closure, complete-assignment-only occurrence-renaming soundness implies |C| >= 2^n.

Root membership means k(R(*,...,*)) is in C. Existential closure means that whenever k(R(s)) is in C and s has at least one unassigned coordinate, there exists an unassigned i for which both k(R(s[i:=0])) and k(R(s[i:=1])) are in C. Universal closure strengthens this to every such i. Complete-only soundness constrains collisions between complete states; all-state soundness constrains collisions between every pair of states in S_n. Both soundness forms use the precise occurrence-renaming relation in Proposition A.

## 2. Sharpness under complete-only soundness

Theorem 1 (analytic consequence): the minimum possible cache size under root membership, existential closure, and complete-only soundness is exactly 2^n. This remains the minimum even if existential closure is replaced by universal closure.

Proof. The lower bound is Proposition B; universal closure implies existential closure. For the upper bound let K = {0,1}^n and C = K. For a residual R(s) define k(R(s)) to be s if s is complete, and the zero bit vector otherwise. Because R is injective, this is a well-defined function on the image of R, rather than a key that depends on hidden traversal history. Extend k arbitrarily to all other CNFs by the zero vector. Complete-state collisions imply identical states, hence identical residuals and the required occurrence-renaming relation (identity relabeling and identity permutation). All reachable keys lie in C, so root membership and universal closure hold. The same witness works at n=0, where the empty bit vector is the only state and key. Thus |C| = 2^n.

This construction clarifies the necessity of a stronger collision contract if a claim counts keys for incomplete states as well. It does not propose a safe general-purpose SAT cache: complete-only soundness expressly permits partial-state aliases.

## 3. Sharpness with all-state soundness and existential closure

Theorem 2 (analytic): with all-state soundness, root membership and existential closure, the minimum possible cache size is 2^(n+1)-1.

Proof. By Proposition A, all-state soundness makes the map s -> k(R(s)) injective. Starting at the root, choose one legal unassigned i at every visited nonterminal state using existential closure and insert both children. Every root-to-leaf path fixes one new coordinate at a time, hence ends after n steps. Two nodes at different depths have different counts of assigned coordinates. Two distinct nodes at the same depth first diverge at a shared branching coordinate; its incompatible fixed values cannot change later. The chosen traversal therefore forms a full binary tree of distinct states and distinct keys, even when the next selector depends on the state. The tree has sum_{d=0}^n 2^d = 2^(n+1)-1 nodes, all in C.

To attain equality, take the all-state key k(R(s)) = s, extending it arbitrarily outside the image of R, and let C consist of the prefix states that assign exactly the first d positions for d=0,...,n. Its size is the same sum. Every cached unfinished state admits the next prefix coordinate and both children are cached. Collisions on source residuals guarantee equality. This establishes a matching cache, not an implementation-time bound.

## 4. Sharpness with all-state soundness and universal closure

Theorem 3 (analytic): with all-state soundness, root membership and universal closure, the minimum possible cache size is 3^n.

Proof. For each s in S_n, successively assign its specified coordinates, leaving the remaining coordinates unassigned. Starting at the root, universal closure ensures cache membership of the key after each assignment. Thus every s in S_n has its key in C. All-state soundness and Proposition A imply injectivity, so |C| >= |S_n| = 3^n. Equality is attained with k(R(s)) = s and C = S_n. The n=0 boundary case yields one key.

All three results analyze different contracts, not different branching implementations for the same contract.

## 5. Reproduction and scope

The companion replay.py rebuilds the source anchored-selector clauses and simplification in integer/Boolean Python. For each partial assignment it calculates a multiset of positive and negative occurrence counts per occurring variable, invariant under injective signed-occurrence renaming. It checks fingerprint distinctness, complete-only witness keys, both universal and existential closure, an adaptive branching tree, and reachability of the full ternary state space for n=0,...,7. evidence.json records the actual outputs. The small finite experiment verifies 3,280 state fingerprints and 255 complete assignments in total (over the eight sizes).

Sample counts (n | complete-only | all-state, existential | all-state, universal):
0 | 1 | 1 | 1
2 | 4 | 7 | 9
4 | 16 | 31 | 81
6 | 64 | 127 | 729
7 | 128 | 255 | 2,187

The source formula includes the fixed four-clause unsatisfiable conflict core. Consequently all these residuals have the same unsatisfiable semantics even though they are structurally distinct under the restricted equivalence. A general SAT solver may use semantic elimination, conflict reasoning, early contradiction detection or a different search interface. No lower bound on arbitrary solver runtime follows. We neither claim a proof of P != NP nor assert that the new analytic statements have passed Lean. Independent mathematical review and a possible Lean formalization are next steps.

## References and provenance

[1] CSLib Frontier PR #17580, “distinguish anchored selector residuals under renaming”, merged 16 December 2026. https://github.com/cslib-community/cslib-frontier/pull/17580

[2] CSLib Frontier PR #17643, “bound exhaustive selector cache cardinality”, merged 17 December 2026 UTC. https://github.com/cslib-community/cslib-frontier/pull/17643. Source modules SelectorResidual.lean and SelectorCache.lean, at merged commit 950a404e5257ead9e8741f16eb69efce585e7c0e (Apache 2.0). The PR records the historic Lean 4.37.0-rc2 audit and permit-listed axioms. The review contributed the flattened occurrence-renaming contract; preserve Samuel Schlesinger’s acknowledged review contribution.

[3] Ilakkuvaselvi Manoharan, LemmaPilot and the P versus NP Problem, SciLayer preprint, 5 December 2026. https://sci-layer.vercel.app/articles/lemmapilot-p-versus-np-research

[4] Ilakkuvaselvi Manoharan, Residual Compression in SAT Search and the P versus NP Problem, SciLayer preprint, 5 December 2026. https://sci-layer.vercel.app/articles/residual-compression-p-versus-np

AI assistance: the note's drafting, analytic extension and finite Python checks were prepared with ChatGPT in the owner-directed Outreach Quest. The cited existing author contributions and review history remain unchanged. This draft is a public-source technical review candidate; independent review, human author accountability and venue acceptance are not asserted.
