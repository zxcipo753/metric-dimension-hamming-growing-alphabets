module
public import Hamming.D4Upper.SeedsBase

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def rowsX11 : List Row4 :=
  [
    (2, 4, 10, 5), (2, 8, 4, 9), (9, 8, 1, 10), (0, 7, 6, 5), (8, 9, 2, 9), (9, 1, 3, 1),
    (6, 2, 8, 2), (10, 6, 8, 6), (2, 10, 6, 3), (8, 4, 9, 1), (3, 3, 0, 0), (1, 2, 5, 6),
    (3, 0, 9, 8), (7, 5, 2, 1), (7, 6, 3, 7), (4, 7, 1, 3), (9, 3, 7, 8), (5, 3, 5, 2),
    (7, 0, 0, 4)
  ]

theorem rowsX11_valid : rowsValid (diagDims 11) rowsX11 = true := by decide

theorem rowsX11_full : checkFullPalette (diagDims 11) rowsX11 = true := by decide

theorem rowsX11_refute : refuteMaskPairs (diagDims 11) rowsX11 (canonPairs forbSeed) = true := by
  decide

def boardX11 : Board 4 (diagDims 11) 19 := mkBoard (diagDims 11) rowsX11 rowsX11_valid

theorem boardX11_ok :
    boardX11.FullPalette ∧ boardX11.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX11.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX11_valid rowsX11_full rowsX11_refute

def rowsX12 : List Row4 :=
  [
    (1, 2, 11, 4), (8, 5, 4, 7), (6, 8, 1, 8), (6, 10, 3, 6), (3, 3, 10, 10), (7, 4, 0, 0),
    (0, 11, 4, 11), (2, 0, 3, 9), (7, 2, 9, 2), (11, 5, 7, 11), (3, 1, 2, 8), (7, 0, 8, 9),
    (1, 3, 6, 5), (10, 4, 1, 1), (10, 9, 1, 4), (4, 6, 2, 5), (10, 7, 0, 9), (9, 1, 9, 6),
    (3, 6, 5, 3), (1, 10, 5, 10), (5, 11, 7, 7)
  ]

theorem rowsX12_valid : rowsValid (diagDims 12) rowsX12 = true := by decide

theorem rowsX12_full : checkFullPalette (diagDims 12) rowsX12 = true := by decide

theorem rowsX12_refute : refuteMaskPairs (diagDims 12) rowsX12 (canonPairs forbSeed) = true := by
  decide

def boardX12 : Board 4 (diagDims 12) 21 := mkBoard (diagDims 12) rowsX12 rowsX12_valid

theorem boardX12_ok :
    boardX12.FullPalette ∧ boardX12.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX12.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX12_valid rowsX12_full rowsX12_refute

end

end Hamming.D4Upper
