import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (M : Fin n → Matrix (Fin 5) (Fin 5) ℂ),
    let isPOVM (X : Fin n → Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
      (∀ j, (X j).PosSemidef) ∧ (∑ j, X j) = 1
    isPOVM M ∧
      (∀ A B : Fin n → Matrix (Fin 5) (Fin 5) ℂ,
        isPOVM A → isPOVM B →
        (∀ j, M j = (1 / 2 : ℂ) • (A j + B j)) →
        A = M ∧ B = M) ∧
      (Finset.univ.val.map (fun j => (M j).rank)).filter (fun r => 2 ≤ r) =
        ({3, 2, 2, 2, 2} : Multiset ℕ)
