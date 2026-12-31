/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.SelectorResidual
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Cache cardinality for exhaustive selector branching

An adaptive branch rule may choose any unassigned selector at each partial state. If a finite
cache contains the initial key and the keys of both children of the chosen branch at every
cached unfinished state, it contains the key of every complete assignment. If equal keys on
residuals of complete assignments imply that the residuals match under
`SelectorResidual.OccurrenceRenames` (injective variable relabeling and arbitrary permutation of
flattened signed literal occurrences), these complete assignments give `2 ^ n` distinct keys.

## Main declarations

* `Cslib.Logic.PL.CNF.SelectorCache.Closed`: initial-key and two-outcome closure conditions.
* `Cslib.Logic.PL.CNF.SelectorCache.card_ge_two_pow`: exponential lower bound on cache
  cardinality under `SelectorResidual.OccurrenceRenames` on complete residuals.
* `SharpBounds.card_ge_three_pow`: sharp all-state lower bound under universal closure.
* `SharpBounds.card_ge_binary_tree`: sharp all-state lower bound under existential closure.
* `SharpBounds.complete_witness`, `SharpBounds.universal_witness`, and
  `SharpBounds.existential_witness`: corresponding attaining caches.

Adapted from Ilakkuvaselvi Manoharan's
[`SatRenamingCache.exponentialRenamedKeys`](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatRenamingCache.lean#L552-L583),
matching its flattened signed-literal occurrence-renaming contract (`OccurrenceRenames`),
scoping key soundness to residuals of complete states, and counting a `Finset` of cache keys
directly.

The companion sharp-cardinality manuscript refines this contract by distinguishing
complete-only and all-state collision soundness, and existential and universal closure.
The added finite cardinality bounds and matching witnesses are mathematical cache-contract
results, not general SAT solver runtime lower bounds.
-/

public section

namespace Cslib.Logic.PL.CNF.SelectorCache

open SelectorResidual (OccurrenceRenames State Vertex eq_of_occurrenceRenames residual)

/-- The cache contains the initial key and, at every cached unfinished selector state, the
keys of both Boolean outcomes for some unassigned selector. The choice can depend on the
state. -/
structure Closed {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key)
    (keys : Finset Key) : Prop where
  /-- The cache contains the key of the initial (all-unassigned) residual. -/
  root_mem : key (residual (fun _ => none)) ∈ keys
  /-- Every cached unfinished state has an unassigned selector whose two Boolean child
  residuals both have keys in the cache. -/
  children_mem : ∀ s : State n, key (residual s) ∈ keys → (∃ i, s i = none) →
    ∃ i, s i = none ∧ ∀ b : Bool, key (residual (Function.update s i (some b))) ∈ keys

private def unassigned {n : Nat} (s : State n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = none)

private theorem unassigned_update {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    unassigned (Function.update s i (some b)) = (unassigned s).erase i := by
  ext j
  by_cases same : j = i <;> simp [unassigned, same]

private theorem complete_mem {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (cache : Closed key keys) (bits : Fin n → Bool) :
    key (residual (fun i => some (bits i))) ∈ keys := by
  classical
  have reach (remaining : Nat) : ∀ s : State n, (unassigned s).card = remaining →
      key (residual s) ∈ keys → (∀ i b, s i = some b → bits i = b) →
      key (residual (fun i => some (bits i))) ∈ keys := by
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro s count cached agrees
      by_cases unfinished : ∃ i, s i = none
      · obtain ⟨i, missing, children⟩ := cache.children_mem s cached unfinished
        have mem : i ∈ unassigned s := by simpa [unassigned] using missing
        have decreases : (unassigned (Function.update s i (some (bits i)))).card < remaining := by
          rw [unassigned_update, ← count]
          exact Finset.card_erase_lt_of_mem mem
        refine ih _ decreases _ rfl (children (bits i)) ?_
        intro j b value
        by_cases same : j = i
        · subst j
          simpa using value
        · exact agrees j b (by simpa [same] using value)
      · have complete : s = fun i => some (bits i) := by
          funext i
          cases value : s i with
          | none => exact (unfinished ⟨i, value⟩).elim
          | some b => rw [agrees i b value]
        exact complete ▸ cached
  exact reach _ _ rfl cache.root_mem (by simp)

/-- A cache closed under exhaustive selector branching has at least `2 ^ n` distinct keys
if equal keys on residuals of complete selector assignments imply that the residuals match
under `SelectorResidual.OccurrenceRenames` (injective variable relabeling and arbitrary
permutation of flattened signed literal occurrences). -/
theorem card_ge_two_pow {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key}
    (sound : ∀ a b : Fin n → Bool,
      key (residual (fun i => some (a i))) = key (residual (fun i => some (b i))) →
        OccurrenceRenames (residual (fun i => some (a i))) (residual (fun i => some (b i))))
    (cache : Closed key keys) : 2 ^ n ≤ keys.card := by
  let label : (Fin n → Bool) ↪ Key :=
    ⟨fun bits => key (residual (fun i => some (bits i))), by
      intro a b sameKey
      have sameState := eq_of_occurrenceRenames (sound a b sameKey)
      funext i
      exact Option.some.inj (congrFun sameState i)⟩
  have covered : Finset.univ.map label ⊆ keys := by
    intro k mem
    obtain ⟨bits, _, rfl⟩ := Finset.mem_map.mp mem
    exact complete_mem cache bits
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using Finset.card_le_card covered

end Cslib.Logic.PL.CNF.SelectorCache

namespace Cslib.Logic.PL.CNF.SelectorCache.SharpBounds

open SelectorResidual (OccurrenceRenames State Vertex eq_of_occurrenceRenames residual)
open scoped BigOperators

/-- All partial-state collisions, not only complete assignments, preserve renaming. -/
@[expose] def AllStateSound {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key) : Prop :=
  ∀ s t : State n, key (residual s) = key (residual t) →
    OccurrenceRenames (residual s) (residual t)

/-- Universal two-outcome closure: every unassigned coordinate is available. -/
structure UniversalClosed {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key)
    (keys : Finset Key) : Prop where
  /-- The initial residual key belongs to the cache. -/
  root_mem : key (residual (fun _ => none)) ∈ keys
  /-- Both outcomes of every unassigned coordinate are cached. -/
  children_mem : ∀ s : State n, key (residual s) ∈ keys →
    ∀ i, s i = none → ∀ b : Bool, key (residual (Function.update s i (some b))) ∈ keys

/-- Universal closure supplies the existential two-child branching condition. -/
theorem UniversalClosed.toClosed {n : Nat} {Key : Type*}
    {key : CNF (Vertex n) → Key} {keys : Finset Key}
    (h : UniversalClosed key keys) : Closed key keys := by
  refine ⟨h.root_mem, ?_⟩
  intro s hs hu
  obtain ⟨i, hi⟩ := hu
  exact ⟨i, hi, h.children_mem s hs i hi⟩

/-- All-state soundness makes the residual-to-cache-key composite injective. -/
theorem allState_injective {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    (sound : AllStateSound key) : Function.Injective (fun s : State n => key (residual s)) :=
  fun _ _ eq => eq_of_occurrenceRenames (sound _ _ eq)

/-- Every partial assignment is cached under universal closure. -/
theorem universal_mem {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (cache : UniversalClosed key keys) (t : State n) :
    key (residual t) ∈ keys := by
  classical
  let restricted : Finset (Fin n) → State n := fun I j => if j ∈ I then t j else none
  have reach (I : Finset (Fin n)) : key (residual (restricted I)) ∈ keys := by
    induction I using Finset.induction_on with
    | empty => simpa [restricted] using cache.root_mem
    | @insert i I fresh ih =>
      cases bit : t i with
      | none =>
        have eq : restricted (insert i I) = restricted I := by
          funext j
          by_cases same : j = i
          · subst j
            simp [restricted, fresh, bit]
          · simp [restricted, same]
        rw [eq]
        exact ih
      | some b =>
        have unset : restricted I i = none := by simp [restricted, fresh]
        have eq : restricted (insert i I) = Function.update (restricted I) i (some b) := by
          funext j
          by_cases same : j = i
          · subst j
            simp [restricted, bit]
          · simp [restricted, same]
        rw [eq]
        exact cache.children_mem (restricted I) ih i unset b
  simpa [restricted] using reach Finset.univ

/-- Universal closure with all-state soundness requires at least three to the n keys. -/
theorem card_ge_three_pow {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (sound : AllStateSound key) (cache : UniversalClosed key keys) :
    3 ^ n ≤ keys.card := by
  let label : State n ↪ Key := ⟨fun s => key (residual s), allState_injective sound⟩
  have covered : Finset.univ.map label ⊆ keys := by
    intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hk
    exact universal_mem cache s
  simpa [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool] using Finset.card_le_card covered

/-- State extension retains every assigned coordinate of the initial state. -/
private def Extends {n : Nat} (s t : State n) : Prop :=
  ∀ i b, s i = some b → t i = some b

private theorem update_extends {n : Nat} {s : State n} {i : Fin n}
    (missing : s i = none) (b : Bool) : Extends s (Function.update s i (some b)) := by
  intro j c value
  have different : j ≠ i := by
    intro same
    subst j
    rw [missing] at value
    contradiction
  simpa [different] using value

private theorem extends_trans {n : Nat} {s t u : State n} :
    Extends s t → Extends t u → Extends s u := by
  intro h₁ h₂ i b hi
  exact h₂ i b (h₁ i b hi)

/-- A cached partial state with m unassigned coordinates has a finite tree of cached
extensions with cardinality plus one equal to 2^(m+1).
No fixed branching order is required. Opposite Boolean children have disjoint extensions. -/
private theorem tree_states {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (cache : Closed key keys) (m : Nat) (s : State n)
    (count : (unassigned s).card = m) (cached : key (residual s) ∈ keys) :
    ∃ T : Finset (State n), T.card + 1 = 2 ^ (m + 1) ∧
      ∀ t ∈ T, key (residual t) ∈ keys ∧ Extends s t := by
  classical
  induction m generalizing s with
  | zero =>
    refine ⟨{s}, by simp, ?_⟩
    intro t ht
    have same : t = s := Finset.mem_singleton.mp ht
    subst t
    exact ⟨cached, fun _ _ h => h⟩
  | succ m ih =>
    have nonempty : (unassigned s).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := nonempty
    have missing_i : s i = none := by simpa [unassigned] using hi
    obtain ⟨j, missing, children⟩ := cache.children_mem s cached ⟨i, missing_i⟩
    have hj : j ∈ unassigned s := by simpa [unassigned] using missing
    have child_count (b : Bool) : (unassigned (Function.update s j (some b))).card = m := by
      rw [unassigned_update, Finset.card_erase_of_mem hj, count]
      omega
    obtain ⟨T₀, card₀, h₀⟩ := ih _ (child_count false) (children false)
    obtain ⟨T₁, card₁, h₁⟩ := ih _ (child_count true) (children true)
    have incompatible₀ (t : State n) (ht : t ∈ T₀) : t j = some false :=
      (h₀ t ht).2 j false (by simp)
    have incompatible₁ (t : State n) (ht : t ∈ T₁) : t j = some true :=
      (h₁ t ht).2 j true (by simp)
    have disjoint : Disjoint T₀ T₁ := Finset.disjoint_left.mpr (by
      intro t ht₀ ht₁
      have clash := (incompatible₀ t ht₀).symm.trans (incompatible₁ t ht₁)
      simp at clash)
    have root_fresh : s ∉ T₀ ∪ T₁ := by
      intro hs
      rcases Finset.mem_union.mp hs with hs | hs
      · have clash := incompatible₀ s hs
        rw [missing] at clash
        contradiction
      · have clash := incompatible₁ s hs
        rw [missing] at clash
        contradiction
    refine ⟨insert s (T₀ ∪ T₁), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem root_fresh, Finset.card_union_of_disjoint disjoint]
      have power : 2 ^ (Nat.succ m + 1) = 2 ^ (m + 1) * 2 := by
        rw [show Nat.succ m + 1 = (m + 1) + 1 by omega, pow_succ]
      rw [power]
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with same | ht
      · subst t
        exact ⟨cached, fun _ _ h => h⟩
      · rcases Finset.mem_union.mp ht with ht | ht
        · exact ⟨(h₀ t ht).1, extends_trans (update_extends missing false) (h₀ t ht).2⟩
        · exact ⟨(h₁ t ht).1, extends_trans (update_extends missing true) (h₁ t ht).2⟩

/-- Existential two-child closure with all-state soundness requires a full binary tree's keys. -/
theorem card_ge_binary_tree {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (sound : AllStateSound key) (cache : Closed key keys) :
    2 ^ (n + 1) - 1 ≤ keys.card := by
  have count : (unassigned (fun _ : Fin n => none)).card = n := by simp [unassigned]
  obtain ⟨T, size, members⟩ := tree_states cache n _ count cache.root_mem
  let label : State n ↪ Key := ⟨fun s => key (residual s), allState_injective sound⟩
  have covered : T.map label ⊆ keys := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hk
    exact (members s hs).1
  have bound : T.card ≤ keys.card := by
    simpa only [Finset.card_map] using Finset.card_le_card covered
  omega

/-- Identity relabeling proves the reflexive occurrence relation. -/
private theorem occurrence_refl {n : Nat} (f : CNF (Vertex n)) : OccurrenceRenames f f := by
  refine ⟨id, Function.injective_id, ?_⟩
  simp

private theorem residual_inj (n : Nat) : Function.Injective (@residual n) := by
  intro s t h
  apply eq_of_occurrenceRenames
  rw [h]
  exact occurrence_refl (residual t)

/-- Extend the inverse selector residual map to all CNFs; keys on other CNFs do not matter. -/
private noncomputable def stateKey (n : Nat) : CNF (Vertex n) → State n :=
  Function.invFun (@residual n)

@[simp] private theorem stateKey_residual (n : Nat) (s : State n) :
    stateKey n (residual s) = s := Function.leftInverse_invFun (residual_inj n) s

private theorem stateKey_sound (n : Nat) : AllStateSound (stateKey n) := by
  intro s t h
  have eq : s = t := by simpa using h
  subst t
  exact occurrence_refl _

/-- Fill unassigned positions with false. This is an alternative witness for the
complete-only contract; it agrees with every full bit assignment. -/
private noncomputable def completeKey (n : Nat) (f : CNF (Vertex n)) : Fin n → Bool :=
  fun i => (stateKey n f i).getD false

@[simp] private theorem completeKey_complete (n : Nat) (bits : Fin n → Bool) :
    completeKey n (residual (fun i => some (bits i))) = bits := by
  funext i
  simp [completeKey]

/-- Matching size-2^n witness, even under universal closure, with soundness restricted
to complete assignments. -/
theorem complete_witness (n : Nat) :
    ∃ (key : CNF (Vertex n) → (Fin n → Bool)) (keys : Finset (Fin n → Bool)),
      keys.card = 2 ^ n ∧ UniversalClosed key keys ∧
      (∀ a b : Fin n → Bool,
        key (residual (fun i => some (a i))) = key (residual (fun i => some (b i))) →
        OccurrenceRenames (residual (fun i => some (a i))) (residual (fun i => some (b i)))) := by
  classical
  refine ⟨completeKey n, Finset.univ, by simp, ?_, ?_⟩
  · exact ⟨Finset.mem_univ _, fun _ _ _ _ _ => Finset.mem_univ _⟩
  · intro a b h
    have eq : a = b := by simpa using h
    subst b
    exact occurrence_refl _

/-- Matching size-3^n universal witness, with all-state soundness. -/
theorem universal_witness (n : Nat) :
    ∃ (key : CNF (Vertex n) → State n) (keys : Finset (State n)),
      keys.card = 3 ^ n ∧ UniversalClosed key keys ∧ AllStateSound key := by
  classical
  refine ⟨stateKey n, Finset.univ, by
    simp [Fintype.card_option, Fintype.card_bool], ?_, stateKey_sound n⟩
  exact ⟨Finset.mem_univ _, fun _ _ _ _ _ => Finset.mem_univ _⟩

/-- A fixed-order prefix code records its length and the assigned Boolean bits. -/
private abbrev PrefixCode (n : Nat) := Σ d : Fin (n + 1), Fin d.val → Bool

private def prefixState {n : Nat} (p : PrefixCode n) : State n :=
  fun i => if h : i.val < p.1.val then some (p.2 ⟨i.val, h⟩) else none

private theorem prefix_injective (n : Nat) : Function.Injective (@prefixState n) := by
  intro p q equal
  have sameLength : p.1 = q.1 := by
    apply Fin.ext
    by_contra different
    rcases lt_or_gt_of_ne different with shorter | longer
    · let i : Fin n := ⟨p.1.val, by have := q.1.isLt; omega⟩
      have mismatch := congrFun equal i
      have inside : i.val < q.1.val := shorter
      have outside : ¬ i.val < p.1.val := by simp [i]
      simp [prefixState, inside, outside] at mismatch
    · let i : Fin n := ⟨q.1.val, by have := p.1.isLt; omega⟩
      have mismatch := congrFun equal i
      have inside : i.val < p.1.val := longer
      have outside : ¬ i.val < q.1.val := by simp [i]
      simp [prefixState, inside, outside] at mismatch
  rcases p with ⟨d, a⟩
  rcases q with ⟨e, b⟩
  change d = e at sameLength
  subst e
  have bits : a = b := by
    funext i
    let j : Fin n := ⟨i.val, by have := i.isLt; have := d.isLt; omega⟩
    have hj : j.val < d.val := i.isLt
    have eq := congrFun equal j
    simpa [prefixState, hj, j] using eq
  exact congrArg (Sigma.mk d) bits

private theorem prefix_sum (n : Nat) :
    (∑ d : Fin (n + 1), 2 ^ d.val) + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have power : 2 ^ (Nat.succ n + 1) = 2 ^ (n + 1) * 2 := by
      rw [show Nat.succ n + 1 = (n + 1) + 1 by omega, pow_succ]
    rw [power]
    omega

/-- Matching fixed-prefix witness for the all-state existential contract. -/
theorem existential_witness (n : Nat) :
    ∃ (key : CNF (Vertex n) → State n) (keys : Finset (State n)),
      keys.card = 2 ^ (n + 1) - 1 ∧ Closed key keys ∧ AllStateSound key := by
  classical
  let label : PrefixCode n ↪ State n := ⟨prefixState, prefix_injective n⟩
  let keys := Finset.univ.map label
  have count : keys.card + 1 = 2 ^ (n + 1) := by
    simpa [keys, Finset.card_map, Finset.card_univ, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_bool] using prefix_sum n
  refine ⟨stateKey n, keys, by omega, ?_, stateKey_sound n⟩
  constructor
  · let root : PrefixCode n := ⟨⟨0, by omega⟩, fun i => Fin.elim0 i⟩
    have equal : label root = fun _ => none := by
      funext i
      simp [label, prefixState, root]
    rw [stateKey_residual, ← equal]
    exact Finset.mem_map.mpr ⟨root, Finset.mem_univ _, rfl⟩
  · intro s cached unfinished
    rw [stateKey_residual] at cached
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp cached
    change (∃ i, prefixState p i = none) at unfinished
    have space : p.1.val < n := by
      obtain ⟨i, hi⟩ := unfinished
      by_contra full
      have h : i.val < p.1.val := by have := i.isLt; omega
      simp [prefixState, h] at hi
    let j : Fin n := ⟨p.1.val, space⟩
    refine ⟨j, by simp [label, prefixState, j], ?_⟩
    intro b
    let next : Fin (n + 1) := ⟨p.1.val + 1, by omega⟩
    let p' : PrefixCode n := ⟨next, fun i =>
      if h : i.val < p.1.val then p.2 ⟨i.val, h⟩ else b⟩
    have equal : label p' = Function.update (label p) j (some b) := by
      funext i
      by_cases same : i = j
      · subst i
        simp [label, prefixState, p', next, j]
      · have unequal : i.val ≠ p.1.val := by
          intro h
          exact same (Fin.ext h)
        by_cases inside : i.val < p.1.val
        · have nextInside : i.val < next.val := by dsimp [next]; omega
          simp [label, prefixState, p', next, same, inside, nextInside]
        · have nextOutside : ¬ i.val < next.val := by dsimp [next]; omega
          simp [label, prefixState, p', next, same, inside, nextOutside]
    rw [stateKey_residual, ← equal]
    exact Finset.mem_map.mpr ⟨p', Finset.mem_univ _, rfl⟩

-- The zero-selector boundary and strict separation at the first size at which all three are strictly separated.
example : (2 : Nat) ^ 0 = 1 ∧ 2 ^ (0 + 1) - 1 = 1 ∧ 3 ^ 0 = 1 := by decide
example : (2 : Nat) ^ 2 = 4 ∧ 2 ^ (2 + 1) - 1 = 7 ∧ 3 ^ 2 = 9 := by decide
example : (2 : Nat) ^ 2 < 2 ^ (2 + 1) - 1 ∧ 2 ^ (2 + 1) - 1 < 3 ^ 2 := by decide

-- At two selectors the existential witness is a legitimate cache but cannot
-- satisfy universal closure; the complete-only witness is not all-state sound.
example : ∃ (key : CNF (Vertex 2) → State 2) (keys : Finset (State 2)),
    keys.card = 7 ∧ Closed key keys ∧ AllStateSound key ∧ ¬ UniversalClosed key keys := by
  obtain ⟨key, keys, size, cache, sound⟩ := existential_witness 2
  have exactSize : keys.card = 7 := by simpa using size
  refine ⟨key, keys, exactSize, cache, sound, ?_⟩
  intro stronger
  have lower := card_ge_three_pow sound stronger
  norm_num at lower
  omega

example : ¬ AllStateSound (completeKey 1) := by
  intro sound
  let s : State 1 := fun _ => none
  let t : State 1 := fun _ => some false
  have sameKey : completeKey 1 (residual s) = completeKey 1 (residual t) := by
    funext i
    simp [completeKey, s, t]
  have sameState : s = t := allState_injective sound sameKey
  have sameCoord := congrFun sameState (0 : Fin 1)
  simp [s, t] at sameCoord

#print axioms card_ge_three_pow
#print axioms card_ge_binary_tree
#print axioms complete_witness
#print axioms universal_witness
#print axioms existential_witness

end Cslib.Logic.PL.CNF.SelectorCache.SharpBounds
