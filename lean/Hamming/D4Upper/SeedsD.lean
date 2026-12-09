module
public import Hamming.D4Upper.SeedsBase

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def rowsX14 : List Row4 :=
  [
    (8, 8, 6, 1), (4, 9, 10, 11), (5, 2, 8, 5), (3, 8, 9, 4), (11, 4, 10, 2), (2, 13, 13, 12),
    (2, 0, 0, 1), (8, 0, 2, 0), (0, 6, 9, 7), (0, 3, 2, 10), (3, 11, 7, 13), (9, 1, 1, 0),
    (6, 4, 3, 11), (1, 12, 1, 8), (9, 2, 4, 8), (13, 12, 8, 6), (7, 7, 7, 5), (10, 6, 12, 3),
    (9, 13, 12, 6), (12, 9, 3, 2), (10, 3, 9, 9), (7, 10, 5, 4), (13, 5, 5, 8), (8, 11, 11, 12)
  ]

theorem rowsX14_valid : rowsValid (diagDims 14) rowsX14 = true := by decide

theorem rowsX14_full : checkFullPalette (diagDims 14) rowsX14 = true := by decide

theorem rowsX14_refute : refuteMaskPairs (diagDims 14) rowsX14 (canonPairs forbSeed) = true := by
  decide

def boardX14 : Board 4 (diagDims 14) 24 := mkBoard (diagDims 14) rowsX14 rowsX14_valid

theorem boardX14_ok :
    boardX14.FullPalette ∧ boardX14.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX14.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX14_valid rowsX14_full rowsX14_refute

end

end Hamming.D4Upper
