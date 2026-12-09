module
public import Hamming.D4Upper.SeedsBase

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def rowsX15 : List Row4 :=
  [
    (12, 3, 3, 9), (11, 14, 13, 10), (10, 5, 8, 7), (3, 9, 14, 1), (8, 0, 4, 5), (1, 6, 11, 10),
    (7, 10, 4, 11), (8, 4, 12, 0), (3, 5, 0, 12), (13, 11, 2, 2), (10, 9, 7, 6), (0, 8, 5, 8),
    (2, 0, 6, 7), (14, 13, 3, 7), (14, 2, 9, 8), (9, 4, 13, 13), (5, 6, 1, 3), (0, 7, 6, 13),
    (13, 8, 10, 1), (4, 10, 1, 9), (3, 7, 7, 4), (8, 11, 5, 11), (13, 1, 12, 12), (6, 14, 11, 3),
    (12, 12, 9, 9), (10, 4, 2, 14)
  ]

theorem rowsX15_valid : rowsValid (diagDims 15) rowsX15 = true := by decide

theorem rowsX15_full : checkFullPalette (diagDims 15) rowsX15 = true := by decide

theorem rowsX15_refute : refuteMaskPairs (diagDims 15) rowsX15 (canonPairs forbSeed) = true := by
  decide

def boardX15 : Board 4 (diagDims 15) 26 := mkBoard (diagDims 15) rowsX15 rowsX15_valid

theorem boardX15_ok :
    boardX15.FullPalette ∧ boardX15.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX15.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX15_valid rowsX15_full rowsX15_refute

end

end Hamming.D4Upper
