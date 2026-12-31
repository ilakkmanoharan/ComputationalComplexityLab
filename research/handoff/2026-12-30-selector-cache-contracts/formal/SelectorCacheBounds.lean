/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan.
Released under Apache 2.0 license.
Authors: Ilakkuvaselvi Manoharan
AI-assisted formalization candidate; validation requires the recorded kernel audit.
-/
module

public import CslibFrontier.Logics.Propositional.CNF.SelectorCache
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

public section

namespace Cslib.Logic.PL.CNF.SelectorCache.SharpBounds

open SelectorResidual (OccurrenceRenames State Vertex eq_of_occurrenceRenames residual)
open scoped BigOperators

/-- All partial-state collisions, not only complete assignments, preserve renaming. -/
def AllStateSound {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key) : Prop :=
  ∀ s t : State n, key (residual s) = key (residual t) →
    OccurrenceRenames (residual s) (residual t)

/-- Universal two-outcome closure: every unassigned coordinate is available. -/
structure UniversalClosed {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key)
    (keys : Finset Key) : Prop where
  root_mem : key (residual (fun _ => none)) ∈ keys
  children_mem : ∀ s : State n, key (residual s) ∈ keys →
    ∀ i, s i = none → ∀ b : Bool, key (residual (Function.update s i (some b))) ∈ keys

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

private def unsetCoords {n : Nat} (s : State n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = none)

private theorem unset_update {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    unsetCoords (Function.update s i (some b)) = (unsetCoords s).erase i := by
  ext j
  by_cases same : j = i <;> simp [unsetCoords, same]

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
    (count : (unsetCoords s).card = m) (cached : key (residual s) ∈ keys) :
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
    have nonempty : (unsetCoords s).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := nonempty
    have missing_i : s i = none := by simpa [unsetCoords] using hi
    obtain ⟨j, missing, children⟩ := cache.children_mem s cached ⟨i, missing_i⟩
    have hj : j ∈ unsetCoords s := by simpa [unsetCoords] using missing
    have child_count (b : Bool) : (unsetCoords (Function.update s j (some b))).card = m := by
      rw [unset_update, Finset.card_erase_of_mem hj, count]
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
  have count : (unsetCoords (fun _ : Fin n => none)).card = n := by simp [unsetCoords]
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
noncomputable def stateKey (n : Nat) : CNF (Vertex n) → State n :=
  Function.invFun (@residual n)

@[simp] theorem stateKey_residual (n : Nat) (s : State n) :
    stateKey n (residual s) = s := Function.leftInverse_invFun (residual_inj n) s

theorem stateKey_sound (n : Nat) : AllStateSound (stateKey n) := by
  intro s t h
  have eq : s = t := by simpa using h
  subst t
  exact occurrence_refl _

/-- Fill unassigned positions with false. This is an alternative witness for the
complete-only contract; it agrees with every full bit assignment. -/
noncomputable def completeKey (n : Nat) (f : CNF (Vertex n)) : Fin n → Bool :=
  fun i => (stateKey n f i).getD false

@[simp] theorem completeKey_complete (n : Nat) (bits : Fin n → Bool) :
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

-- The zero-selector boundary and strict separation at the first nontrivial size.
example : (2 : Nat) ^ 0 = 1 ∧ 2 ^ (0 + 1) - 1 = 1 ∧ 3 ^ 0 = 1 := by decide
example : (2 : Nat) ^ 2 = 4 ∧ 2 ^ (2 + 1) - 1 = 7 ∧ 3 ^ 2 = 9 := by decide
example : (2 : Nat) ^ 2 < 2 ^ (2 + 1) - 1 ∧ 2 ^ (2 + 1) - 1 < 3 ^ 2 := by decide

#print axioms card_ge_three_pow
#print axioms card_ge_binary_tree
#print axioms complete_witness
#print axioms universal_witness
#print axioms existential_witness

end Cslib.Logic.PL.CNF.SelectorCache.SharpBounds
