import Mathlib

def CPECCIntermediateRange.IsCode {n m : ℕ} (t w : ℕ)
    (classes : Fin m → Finset (Finset (Fin n))) : Prop :=
  0 < m ∧
  (∀ i (support : Finset (Fin n)), support ∈ classes i → support.card = w) ∧
  (∀ i (hot : Finset (Fin n)), hot.card = t →
    ∃ support ∈ classes i, Disjoint support hot) ∧
  (∀ i j, i ≠ j → ∀ support ∈ classes i, ∀ other ∈ classes j,
    (support ∩ other).card ≤ 1)

def wishpool_target_prop : Prop :=
  ∃ (size : ℕ → ℕ → ℕ → ℕ)
    (construct : (n t w : ℕ) → Fin (size n t w) → Finset (Finset (Fin n))),
    ∀ (n t w : ℕ), 8 ≤ w → w - 3 ≤ t →
      t < (w - 3) * ((w - 2) / 3) - 1 → t + w ≤ n →
      CPECCIntermediateRange.IsCode t w (construct n t w) ∧
        (∀ (m : ℕ) (other : Fin m → Finset (Finset (Fin n))),
          CPECCIntermediateRange.IsCode t w other → m ≤ size n t w)
