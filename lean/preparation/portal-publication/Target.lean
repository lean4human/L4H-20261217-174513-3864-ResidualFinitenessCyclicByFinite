import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G] [Group.ResiduallyFinite G],
    (∀ H : Subgroup G, ¬ H.FiniteIndex → Finite H) →
    ∃ C : Subgroup G, IsCyclic C ∧ C.Normal ∧ C.FiniteIndex