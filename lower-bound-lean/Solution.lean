module

public import BidiscBohr.CertAssembly
import BidiscBohr

@[expose] public section

namespace Optim.BohrRadius

theorem c59a_bidisc_bohr_lower_bound :
    BddAbove (insert 0 {radius : ℝ | 0 < radius ∧ IsBohrAdmissible radius}) ∧
    IsBohrAdmissible ((2101 : ℝ) / 6938) ∧
    (2101 : ℝ) / 6938 ≤ bohrRadius :=
  ⟨bddAbove_admissibleSet, bohrRadius_c59a_certified⟩

end Optim.BohrRadius
