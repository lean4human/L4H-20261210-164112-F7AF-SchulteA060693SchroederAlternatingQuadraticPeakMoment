-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.Invariants.SchroederPeakAlternatingQuadraticMoment

open scoped BigOperators
open D5.S1.Recurrence.Invariants.SchroederPeakAlternatingQuadraticMoment

private theorem a060693_count_eq (n k : Nat) : a060693PeakCount n k = T n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      cases n with
      | zero =>
          rw [a060693PeakCount, T, schroeder, Finset.filter_singleton]
          have hp : peaks [] = 0 := rfl
          rw [hp]
          by_cases hk : k = 0
          · subst k
            simp
          · simp [hk,Ne.symm hk]
      | succ n =>
          rw [a060693PeakCount, T_first_return_recurrence]
          have hprev (b : Nat) : a060693PeakCount n b = T n b :=
            ih n (by omega) b
          have hsum :
              (∑ i : Fin n, ∑ j : Fin (k + 1),
                a060693PeakCount ((i : Nat) + 1) j *
                  a060693PeakCount (n - ((i : Nat) + 1)) (k - (j : Nat))) =
              (∑ i : Fin n, ∑ j : Fin (k + 1),
                T ((i : Nat) + 1) j * T (n - ((i : Nat) + 1)) (k - (j : Nat))) := by
            apply Finset.sum_congr rfl
            intro i _
            have hi : (i : Nat) < n := i.isLt
            apply Finset.sum_congr rfl
            intro j _
            rw [ih ((i : Nat) + 1) (by omega) (j : Nat),
              ih (n - ((i : Nat) + 1)) (by omega) (k - (j : Nat))]
          rw [hsum]
          simp only [hprev]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [a060693_count_eq] using (schulte_a060693 n)
