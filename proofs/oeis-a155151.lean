import OMAStatements.S_oeis_a155151

open OMA.S_oeis_a155151
theorem OMA.solution : type_of% @OMA.S_oeis_a155151.main := by
  rintro p _ ⟨n, k, _, _, h⟩
  rw [← h, show T n k = (2*n+1)*(2*k+1)+1 by rw [T]; ring, Nat.add_sub_cancel]
  exact Nat.not_prime_mul (by omega) (by omega)
