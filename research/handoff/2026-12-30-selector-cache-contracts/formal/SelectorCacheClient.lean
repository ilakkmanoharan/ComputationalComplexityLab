/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan.
Released under Apache 2.0 license.
AI-assisted public-surface client test for the upstream-style candidate.
-/
module

import CslibFrontier.Logics.Propositional.CNF.SelectorCache

namespace Cslib.Logic.PL.CNF.SelectorCache.SharpBounds

open SelectorResidual (OccurrenceRenames State Vertex residual)

-- Clients of the public module can introduce its soundness predicate.
example {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    (h : ∀ s t : State n, key (residual s) = key (residual t) →
      OccurrenceRenames (residual s) (residual t)) : AllStateSound key := by
  intro s t equal
  exact h s t equal

-- And can apply the public lower bound with a supplied soundness proof.
example {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (h : AllStateSound key) (c : UniversalClosed key keys) :
    3 ^ n ≤ keys.card := card_ge_three_pow h c

end Cslib.Logic.PL.CNF.SelectorCache.SharpBounds
