import Mathlib

namespace CyclicConjugates

variable {G : Type*} [Group G]

def orbitPoint (x y : G) (j : ℕ) : G := (x ^ j)⁻¹ * y * x ^ j

def consecutiveQuotient (x y : G) (j : ℕ) : G :=
  (orbitPoint x y j)⁻¹ * orbitPoint x y (j + 1)

theorem is_conjugate_of_commutator (x y : G) (j : ℕ) :
    consecutiveQuotient x y j = (x ^ j)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j := by
  unfold consecutiveQuotient orbitPoint
  rw [pow_succ']
  group

theorem telescoping_product (x y : G) (n : ℕ) :
    ((List.range n).map (consecutiveQuotient x y)).prod =
      (orbitPoint x y 0)⁻¹ * orbitPoint x y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      consecutiveQuotient]
    group

private theorem prod_mem_of_forall (H : Subgroup G) (xs : List G)
    (h : ∀ a ∈ xs, a ∈ H) : xs.prod ∈ H := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact H.mul_mem (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem omit_final_conjugate_of_commute (x y : G) (n : ℕ)
    (period : Commute (x ^ (n + 1)) y) :
    Subgroup.closure (Set.range fun j : Fin (n + 1) => consecutiveQuotient x y j.val) =
      Subgroup.closure (Set.range fun j : Fin n => consecutiveQuotient x y j.val) := by
  let H := Subgroup.closure (Set.range fun j : Fin n => consecutiveQuotient x y j.val)
  have productMem : ((List.range n).map (consecutiveQuotient x y)).prod ∈ H := by
    apply prod_mem_of_forall
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact Subgroup.subset_closure ⟨⟨j, List.mem_range.mp hj⟩, rfl⟩
  have completeProduct : ((List.range (n + 1)).map (consecutiveQuotient x y)).prod = 1 := by
    have orbitCloses : orbitPoint x y (n + 1) = y := by
      rw [orbitPoint, mul_assoc, ← period.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [telescoping_product, orbitCloses]
    simp [orbitPoint]
  rw [List.range_succ, List.map_append, List.prod_append] at completeProduct
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at completeProduct
  have lastMem : consecutiveQuotient x y n ∈ H := by
    rw [show consecutiveQuotient x y n = (((List.range n).map (consecutiveQuotient x y)).prod)⁻¹
      from eq_inv_of_mul_eq_one_right completeProduct]
    exact H.inv_mem productMem
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    by_cases before : j.val < n
    · exact Subgroup.subset_closure ⟨⟨j, before⟩, rfl⟩
    · have last : j.val = n := by have := j.isLt; omega
      change consecutiveQuotient x y j.val ∈ H
      rw [last]
      exact lastMem
  · apply Subgroup.closure_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, rfl⟩

theorem omit_final_conjugate (x y : G) (n : ℕ) (period : x ^ (n + 1) = 1) :
    Subgroup.closure (Set.range fun j : Fin (n + 1) => consecutiveQuotient x y j.val) =
      Subgroup.closure (Set.range fun j : Fin n => consecutiveQuotient x y j.val) := by
  apply omit_final_conjugate_of_commute
  rw [period]
  exact Commute.one_left y

theorem all_natural_conjugates_generated_by_prefix (x y : G) (n : ℕ)
    (period : x ^ (n + 1) = 1) :
    Subgroup.closure (Set.range fun j : ℕ =>
      (x ^ j)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j) =
    Subgroup.closure (Set.range fun j : Fin n =>
      (x ^ j.val)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j.val) := by
  simp only [← is_conjugate_of_commutator]
  rw [← omit_final_conjugate x y n period]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    let k : Fin (n + 1) := ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have power : x ^ j = x ^ k.val := by
      change x ^ j = x ^ (j % (n + 1))
      calc
        x ^ j = x ^ (j % (n + 1) + (n + 1) * (j / (n + 1))) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]
    refine Subgroup.subset_closure ⟨k, ?_⟩
    simp only [is_conjugate_of_commutator, power]
  · apply Subgroup.closure_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j.val, rfl⟩

theorem all_cyclic_conjugates_generated_by_orbit_prefix (x y : G) (n : ℕ)
    (period : Commute (x ^ (n + 1)) y) :
    Subgroup.closure (Set.range fun j : ℤ =>
      (x ^ j)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j) =
    Subgroup.closure (Set.range fun j : Fin n =>
      (x ^ j.val)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j.val) := by
  simp only [← is_conjugate_of_commutator]
  rw [← omit_final_conjugate_of_commute x y n period]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    let m : ℤ := (n : ℤ) + 1
    let r : Fin (n + 1) := ⟨(j % m).toNat, by
      have nonneg := Int.emod_nonneg j (by dsimp [m]; omega : m ≠ 0)
      have bound := Int.emod_lt_of_pos j (by dsimp [m]; omega : 0 < m)
      change (j % m).toNat < n + 1
      have hm : m = (n : ℤ) + 1 := rfl
      omega⟩
    have rCast : (r.val : ℤ) = j % m := Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by dsimp [m]; omega))
    have commuteY : Commute (x ^ m) y := by
      simpa [m, ← zpow_natCast] using period
    have commuteX : Commute (x ^ m) x := (Commute.refl x).zpow_left m
    let c := y⁻¹ * x⁻¹ * y * x
    let q := (x ^ m) ^ (j / m)
    have commuteQ : Commute q c :=
      (((commuteY.inv_right.mul_right commuteX.inv_right).mul_right commuteY).mul_right
        commuteX).zpow_left (j / m)
    have fixed : q⁻¹ * c * q = c := by
      rw [mul_assoc, ← commuteQ.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    have power : x ^ j = q * x ^ r.val := by
      calc
        x ^ j = x ^ (j % m + m * (j / m)) := by rw [Int.emod_add_mul_ediv]
        _ = _ := by rw [add_comm, zpow_add, zpow_mul, ← rCast, zpow_natCast]
    refine Subgroup.subset_closure ⟨r, ?_⟩
    change consecutiveQuotient x y r.val = (x ^ j)⁻¹ * c * x ^ j
    rw [is_conjugate_of_commutator, power]
    change (x ^ r.val)⁻¹ * c * x ^ r.val = (q * x ^ r.val)⁻¹ * c * (q * x ^ r.val)
    calc
      _ = (x ^ r.val)⁻¹ * (q⁻¹ * c * q) * x ^ r.val := by rw [fixed]
      _ = _ := by group
  · apply Subgroup.closure_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨(j.val : ℤ), by simp [is_conjugate_of_commutator]⟩

theorem all_cyclic_conjugates_generated_by_prefix (x y : G) (n : ℕ)
    (period : x ^ (n + 1) = 1) :
    Subgroup.closure (Set.range fun j : ℤ =>
      (x ^ j)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j) =
    Subgroup.closure (Set.range fun j : Fin n =>
      (x ^ j.val)⁻¹ * (y⁻¹ * x⁻¹ * y * x) * x ^ j.val) := by
  apply all_cyclic_conjugates_generated_by_orbit_prefix
  rw [period]
  exact Commute.one_left y

end CyclicConjugates

#print axioms CyclicConjugates.is_conjugate_of_commutator
#print axioms CyclicConjugates.omit_final_conjugate

#print axioms CyclicConjugates.all_natural_conjugates_generated_by_prefix

#print axioms CyclicConjugates.all_cyclic_conjugates_generated_by_prefix

#print axioms CyclicConjugates.all_cyclic_conjugates_generated_by_orbit_prefix
