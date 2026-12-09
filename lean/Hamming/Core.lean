module

public import Hamming.Core.Basic
public import Hamming.Core.Copying
public import Hamming.Core.LocalGraph
public import Hamming.Core.Consequences
public import Hamming.Core.Dominant

@[expose] public section

/-!
# Core Board Theory, Slices, Dominant Factor, and Non-Monotonicity (`Hamming.Core`)

Root module for Worker M1, assembling `coreContract : Hamming.Contracts.CoreContract` and
re-exporting:
- `Hamming.Core.coreContract`
- `Hamming.Core.cor1_slices_nonconvex`
- `Hamming.Core.cor6_locus_and_slice`
- `Hamming.Core.prop6_dominant_factor`
- `Hamming.Core.prop9_non_monotone`
-/

namespace Hamming.Core

/-- Shared `CoreContract` proved by Worker M1 and consumed read-only by Workers M2–M5. -/
theorem coreContract : Hamming.Contracts.CoreContract :=
  { augment_repeatable := augment_repeatable
    change_alphabets := change_alphabets
    project_le := project_le
    unit_factor_eq := unit_factor_eq
    delete_all_missing_repeatable := delete_all_missing_repeatable
    union_family_repeatable := union_family_repeatable
    seed_plus_library_resolves := seed_plus_library_resolves
    diag_limit_exists := diag_limit_exists
    diag_limit_le_of_repeatable := diag_limit_le_of_repeatable
    diag_limit_ge_of_repeatable_lb := diag_limit_ge_of_repeatable_lb
    local_pair_owner_unique := local_pair_owner_unique
    local_repeatable_structure := local_repeatable_structure
    disjoint_mask_unique := disjoint_mask_unique
    bipartite_singleton_forest := bipartite_singleton_forest
    d3_projection_lower := d3_projection_lower }

end Hamming.Core
