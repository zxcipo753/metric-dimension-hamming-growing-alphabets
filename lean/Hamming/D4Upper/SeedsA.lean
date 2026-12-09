module
public import Hamming.D4Upper.SeedsBase

@[expose] public section

namespace Hamming.D4Upper

open Hamming.Contracts Hamming.SpecGate

section
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def rowsX2 : List Row4 :=
  [
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
  ]

theorem rowsX2_valid : rowsValid (diagDims 2) rowsX2 = true := by decide

theorem rowsX2_full : checkFullPalette (diagDims 2) rowsX2 = true := by decide

theorem rowsX2_refute : refuteMaskPairs (diagDims 2) rowsX2 (canonPairs forbSeed) = true := by
  decide

def boardX2 : Board 4 (diagDims 2) 4 := mkBoard (diagDims 2) rowsX2 rowsX2_valid

theorem boardX2_ok :
    boardX2.FullPalette ∧ boardX2.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX2.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX2_valid rowsX2_full rowsX2_refute

def rowsX3 : List Row4 :=
  [
    (0, 1, 1, 2), (0, 2, 2, 1), (1, 0, 0, 1), (1, 0, 2, 2), (2, 0, 1, 1), (1, 2, 0, 0)
  ]

theorem rowsX3_valid : rowsValid (diagDims 3) rowsX3 = true := by decide

theorem rowsX3_full : checkFullPalette (diagDims 3) rowsX3 = true := by decide

theorem rowsX3_refute : refuteMaskPairs (diagDims 3) rowsX3 (canonPairs forbSeed) = true := by
  decide

def boardX3 : Board 4 (diagDims 3) 6 := mkBoard (diagDims 3) rowsX3 rowsX3_valid

theorem boardX3_ok :
    boardX3.FullPalette ∧ boardX3.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX3.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX3_valid rowsX3_full rowsX3_refute

def rowsX4 : List Row4 :=
  [
    (0, 3, 2, 3), (1, 1, 0, 1), (0, 0, 1, 1), (0, 2, 3, 0), (0, 0, 3, 2), (2, 1, 2, 1),
    (3, 2, 0, 3)
  ]

theorem rowsX4_valid : rowsValid (diagDims 4) rowsX4 = true := by decide

theorem rowsX4_full : checkFullPalette (diagDims 4) rowsX4 = true := by decide

theorem rowsX4_refute : refuteMaskPairs (diagDims 4) rowsX4 (canonPairs forbSeed) = true := by
  decide

def boardX4 : Board 4 (diagDims 4) 7 := mkBoard (diagDims 4) rowsX4 rowsX4_valid

theorem boardX4_ok :
    boardX4.FullPalette ∧ boardX4.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX4.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX4_valid rowsX4_full rowsX4_refute

def rowsX5 : List Row4 :=
  [
    (0, 0, 0, 0), (0, 4, 0, 1), (2, 2, 3, 2), (3, 3, 4, 0), (1, 2, 4, 2), (4, 4, 1, 4),
    (0, 3, 2, 4), (2, 1, 1, 2), (1, 1, 3, 3)
  ]

theorem rowsX5_valid : rowsValid (diagDims 5) rowsX5 = true := by decide

theorem rowsX5_full : checkFullPalette (diagDims 5) rowsX5 = true := by decide

theorem rowsX5_refute : refuteMaskPairs (diagDims 5) rowsX5 (canonPairs forbSeed) = true := by
  decide

def boardX5 : Board 4 (diagDims 5) 9 := mkBoard (diagDims 5) rowsX5 rowsX5_valid

theorem boardX5_ok :
    boardX5.FullPalette ∧ boardX5.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX5.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX5_valid rowsX5_full rowsX5_refute

def rowsX6 : List Row4 :=
  [
    (0, 3, 0, 0), (4, 1, 1, 1), (2, 4, 2, 2), (3, 3, 3, 3), (4, 4, 4, 0), (5, 4, 5, 5),
    (1, 2, 2, 1), (2, 5, 0, 3), (1, 1, 0, 2), (0, 0, 5, 1), (5, 4, 3, 4)
  ]

theorem rowsX6_valid : rowsValid (diagDims 6) rowsX6 = true := by decide

theorem rowsX6_full : checkFullPalette (diagDims 6) rowsX6 = true := by decide

theorem rowsX6_refute : refuteMaskPairs (diagDims 6) rowsX6 (canonPairs forbSeed) = true := by
  decide

def boardX6 : Board 4 (diagDims 6) 11 := mkBoard (diagDims 6) rowsX6 rowsX6_valid

theorem boardX6_ok :
    boardX6.FullPalette ∧ boardX6.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX6.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX6_valid rowsX6_full rowsX6_refute

def rowsX7 : List Row4 :=
  [
    (1, 0, 0, 1), (4, 4, 6, 5), (6, 5, 0, 3), (3, 3, 3, 4), (0, 6, 6, 2), (5, 0, 4, 5),
    (3, 6, 0, 6), (6, 1, 1, 0), (1, 2, 1, 5), (2, 3, 3, 3), (5, 4, 5, 2), (1, 3, 2, 0)
  ]

theorem rowsX7_valid : rowsValid (diagDims 7) rowsX7 = true := by decide

theorem rowsX7_full : checkFullPalette (diagDims 7) rowsX7 = true := by decide

theorem rowsX7_refute : refuteMaskPairs (diagDims 7) rowsX7 (canonPairs forbSeed) = true := by
  decide

def boardX7 : Board 4 (diagDims 7) 12 := mkBoard (diagDims 7) rowsX7 rowsX7_valid

theorem boardX7_ok :
    boardX7.FullPalette ∧ boardX7.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX7.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX7_valid rowsX7_full rowsX7_refute

def rowsX8 : List Row4 :=
  [
    (7, 5, 7, 1), (1, 7, 6, 6), (5, 0, 1, 0), (2, 5, 2, 7), (3, 7, 3, 2), (0, 6, 5, 0),
    (6, 3, 4, 3), (1, 4, 4, 5), (1, 2, 2, 2), (2, 0, 0, 4), (5, 4, 7, 3), (0, 1, 1, 1),
    (4, 1, 5, 4), (3, 3, 0, 6)
  ]

theorem rowsX8_valid : rowsValid (diagDims 8) rowsX8 = true := by decide

theorem rowsX8_full : checkFullPalette (diagDims 8) rowsX8 = true := by decide

theorem rowsX8_refute : refuteMaskPairs (diagDims 8) rowsX8 (canonPairs forbSeed) = true := by
  decide

def boardX8 : Board 4 (diagDims 8) 14 := mkBoard (diagDims 8) rowsX8 rowsX8_valid

theorem boardX8_ok :
    boardX8.FullPalette ∧ boardX8.Resolves ∧
      (∀ I J L R : Finset (Fin 4),
        boardX8.HasPartialRel I J → SignatureClosure cyclicSigSet (L, R) →
        Disjoint I L → Disjoint J R → I ∪ L ≠ J ∪ R) :=
  certify_seed rowsX8_valid rowsX8_full rowsX8_refute

end

end Hamming.D4Upper
