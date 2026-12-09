module
public import Hamming.D4Upper.Refutation

@[expose] public section

namespace Hamming.D4Upper

def dimsV : Fin 4 → ℕ := ![11, 15, 15, 15]

def rowsV : List Row4 :=
  [
    (0, 0, 0, 0), (0, 1, 1, 1), (0, 2, 2, 2), (1, 3, 3, 3), (1, 4, 4, 4), (1, 5, 5, 5),
    (2, 6, 6, 0), (2, 7, 7, 1), (3, 8, 7, 2), (3, 9, 8, 3), (4, 10, 8, 4), (4, 11, 6, 5),
    (5, 0, 9, 6), (5, 1, 10, 7), (6, 2, 11, 7), (6, 3, 12, 8), (7, 4, 13, 8), (7, 5, 14, 6),
    (8, 12, 0, 9), (8, 13, 1, 10), (9, 13, 2, 11), (9, 14, 3, 12), (10, 14, 4, 13), (10, 12, 5, 14)
  ]

theorem rowsV_valid : rowsValid dimsV rowsV = true := by decide

theorem rowsV_full : checkFullPalette dimsV rowsV = true := by decide

def allowV (m n : ℕ) : Bool :=
  decide (m < 16 ∧ n < 16) && (47267730757113040414842645933504174950255766147259917071114235093107506937856).testBit (m * 16 + n)

def forbV (m n : ℕ) : Bool :=
  (m != 0 || n != 0) && !allowV m n

theorem forbV_symm (m n : ℕ) : forbV m n = forbV n m := by
  by_cases hm : m < 16
  · by_cases hn : n < 16
    · have h : ∀ a b : Fin 16, forbV a.val b.val = forbV b.val a.val := by decide
      exact h ⟨m, hm⟩ ⟨n, hn⟩
    · have h1 : allowV m n = false := by simp [allowV, hn]
      have h2 : allowV n m = false := by simp [allowV, hn]
      have hne1 : (m != 0 || n != 0) = true := by
        cases n with
        | zero => omega
        | succ _ => simp
      have hne2 : (n != 0 || m != 0) = true := by
        cases n with
        | zero => omega
        | succ _ => simp
      simp [forbV, h1, h2, hne1, hne2]
  · have h1 : allowV m n = false := by simp [allowV, hm]
    have h2 : allowV n m = false := by simp [allowV, hm]
    have hne1 : (m != 0 || n != 0) = true := by
      cases m with
      | zero => omega
      | succ _ => simp
    have hne2 : (n != 0 || m != 0) = true := by
      cases m with
      | zero => omega
      | succ _ => simp
    simp [forbV, h1, h2, hne1, hne2]

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem rowsV_refute : refuteMaskPairs dimsV rowsV (canonPairs forbV) = true := by
  decide

end

end Hamming.D4Upper
