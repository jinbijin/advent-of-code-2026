module

namespace FulminatingFarmland

public structure NextWaypointResult (prev : Nat) (mod : Nat) (rem : Fin mod) where
  value : Nat
  value_gt_prev : prev < value
  value_le_add_prev_mod : value <= prev + mod
  value_mod_mod_eq_rem : value % mod = rem

public def nextWaypoint (prev : Nat) (mod : Nat) (rem : Fin mod) (zero_lt_mod : 0 < mod) : NextWaypointResult prev mod rem :=
{
  value := (((prev + mod - rem) / mod) * mod + rem)
  value_gt_prev :=
    by
      have h : prev + (mod - rem) < ((prev + mod - rem) / mod) * mod + rem + (mod - rem) :=
        by
          have p : rem <= mod := by exact Nat.le_of_lt <| Fin.isLt rem
          rewrite [Nat.add_assoc, ← Nat.add_sub_assoc p, ← Nat.add_sub_assoc p, Nat.add_sub_self_left]
          have h' : (prev + mod - rem) / mod < ((prev + mod - rem) / mod * mod + mod) / mod :=
            by
              rewrite [← Nat.add_one_mul, Nat.mul_div_cancel _ zero_lt_mod]
              simp
          exact Nat.lt_of_div_lt_div h'
      exact Nat.add_lt_add_iff_right.mp h
  value_le_add_prev_mod :=
    by
      have p : rem <= prev + mod :=
        by
          apply Nat.le_add_left_of_le
          exact Nat.le_of_lt <| Fin.isLt rem
      have h : ((prev + mod - rem) / mod) * mod + rem - rem <= prev + mod - rem :=
        by
          rewrite [Nat.add_sub_cancel]
          apply Nat.div_mul_le_self
      exact (Nat.sub_le_sub_iff_right p).mp h
  value_mod_mod_eq_rem :=
    by
      -- By definition of `rem`, we have `rem % mod = rem`
      have p : (rem % mod = rem) := by exact Nat.mod_eq_of_lt <| Fin.isLt rem
      rewrite [p.symm]
      -- We then add `% mod` in the left hand side of the outermost `+`, see that `mod % mod = 0` and rewrite from there
      rewrite [← Nat.mod_add_mod, ← Nat.mul_mod_mod, Nat.mod_self, Nat.mul_zero, Nat.mod_add_mod, Nat.zero_add]
      -- until we reach the goal `rem % mod % mod = rem % mod`
      apply Nat.mod_mod
}

end FulminatingFarmland
