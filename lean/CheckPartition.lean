import Partition
open Conditioning Finset

example : partition (∅ : Finset (Finset ℕ)) (insert 1 ∅) ∅ 0 = 1 := by
  rw [partition_step (v := {1}) (x := 1) (s := ∅) _ (by decide) (by decide) (by decide)]
  simp [partition_base (∅ : Finset (Finset ℕ)) (d := ∅) (by decide)]

-- The edge excludes exactly one of four possible extensions.
example : partition ({({1,2} : Finset ℕ)}) {1,2} ∅ 1 = 3 := by
  unfold partition
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (fibre ({({1,2} : Finset ℕ)}) {1,2} ∅).card = 3 by decide)

#print axioms Conditioning.cut_nonneg
#print axioms Conditioning.cut_erase
#print axioms Conditioning.restrict_fibre
#print axioms Conditioning.cut_sum
#print axioms Conditioning.insert_free
#print axioms Conditioning.partition_step
#print axioms Conditioning.partition_pos
#print axioms Conditioning.partition_growth
#print axioms Conditioning.log_growth
#print axioms Conditioning.partition_mono
#print axioms Conditioning.partition_base
#print axioms Conditioning.restricted_log
#print axioms Conditioning.partition_log
#print axioms Conditioning.log_peak
#print axioms Conditioning.fibre_density
#print axioms Conditioning.density_cost
#print axioms Conditioning.free_change
#print axioms Conditioning.target_change
#print axioms Conditioning.unrestricted_ratio
#print axioms Conditioning.mid_density
#print axioms Conditioning.far_density
