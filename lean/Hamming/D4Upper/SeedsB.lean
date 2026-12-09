module
public import Hamming.D4Upper.SeedsBase

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def rowsX9 : List Row4 :=
  [
    (4, 1, 6, 2), (2, 0, 0, 8), (0, 5, 4, 6), (3, 7, 3, 2), (2, 5, 7, 7), (8, 0, 7, 4),
    (2, 2, 0, 5), (0, 3, 2, 6), (7, 2, 8, 0), (3, 8, 0, 3), (8, 3, 1, 1), (6, 4, 8, 6),
    (4, 2, 5, 0), (8, 6, 3, 7), (1, 1, 1, 3), (5, 4, 1, 7)
  ]

theorem rowsX9_valid : rowsValid (diagDims 9) rowsX9 = true := by decide

theorem rowsX9_full : checkFullPalette (diagDims 9) rowsX9 = true := by decide

theorem rowsX9_refute : refuteMaskPairs (diagDims 9) rowsX9 (canonPairs forbSeed) = true := by
  decide

def boardX9 : Board 4 (diagDims 9) 16 := mkBoard (diagDims 9) rowsX9 rowsX9_valid

theorem boardX9_ok :
    boardX9.FullPalette ∧ boardX9.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX9.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX9_valid rowsX9_full rowsX9_refute

def rowsX10 : List Row4 :=
  [
    (7, 0, 2, 2), (8, 3, 5, 8), (1, 9, 9, 3), (8, 4, 6, 6), (4, 2, 1, 9), (4, 4, 5, 1),
    (3, 6, 7, 9), (2, 7, 8, 0), (3, 5, 3, 3), (3, 0, 4, 5), (7, 1, 1, 5), (5, 1, 3, 2),
    (4, 9, 6, 8), (8, 6, 9, 4), (0, 7, 0, 7), (6, 8, 0, 0), (9, 8, 8, 7)
  ]

theorem rowsX10_valid : rowsValid (diagDims 10) rowsX10 = true := by decide

theorem rowsX10_full : checkFullPalette (diagDims 10) rowsX10 = true := by decide

theorem rowsX10_refute : refuteMaskPairs (diagDims 10) rowsX10 (canonPairs forbSeed) = true := by
  decide

def boardX10 : Board 4 (diagDims 10) 17 := mkBoard (diagDims 10) rowsX10 rowsX10_valid

theorem boardX10_ok :
    boardX10.FullPalette ∧ boardX10.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX10.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX10_valid rowsX10_full rowsX10_refute

end

end Hamming.D4Upper
