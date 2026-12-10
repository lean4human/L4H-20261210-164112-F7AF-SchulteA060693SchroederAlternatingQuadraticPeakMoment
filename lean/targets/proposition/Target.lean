import Mathlib

open scoped BigOperators

/-- Peak-counted large Schroeder paths, by first return. -/
def a060693PeakCount : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      a060693PeakCount n k +
      (if 0 < k then a060693PeakCount n (k - 1) else 0) +
      ∑ i : Fin n, ∑ j : Fin (k + 1),
        a060693PeakCount ((i : Nat) + 1) j *
          a060693PeakCount (n - ((i : Nat) + 1)) (k - (j : Nat))
termination_by n k => n
decreasing_by all_goals omega

def wishpool_target_prop : Prop :=
  ∀ n : Nat,
    (∑ k : Fin (n + 1), (-1 : Int) ^ (k : Nat) *
      (a060693PeakCount n k : Int) * ((n : Int) + 1 - (k : Nat)) ^ 2) =
        (n : Int) ^ 2 + n + 1
