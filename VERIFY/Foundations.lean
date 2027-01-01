module
public import GeneralMultibrot.ActualParameterBoettcher
public import GeneralMultibrot.AllDegrees

public section

/-- Global connectedness, compactness and fullness of the bounded-orbit set.
Local connectedness is a separate theorem. -/
theorem GeneralMultibrot.multibrot_compact_connected_full (d : ℕ) (hd : 2 ≤ d) :
    let M : Set ℂ := {c : ℂ | Bornology.IsBounded
      (Set.range (fun n : ℕ => ((fun z : ℂ => z ^ d + c)^[n]) (0 : ℂ)))}
    IsCompact M ∧ IsConnected M ∧ IsConnected Mᶜ := by
  exact ⟨GeneralMultibrot.isCompact_multibrotSet_of_two_le hd,
    (GeneralMultibrot.ActualParameterBoettcher.actual_parameter_chart_bij_and_connected d hd).2,
    GeneralMultibrot.multibrotSet_compl_connected hd⟩

#print axioms GeneralMultibrot.multibrot_compact_connected_full
#print axioms GeneralMultibrot.ActualParameterBoettcher.actual_parameter_chart_bij_and_connected
#print axioms GeneralMultibrot.multibrotSet_compl_connected
#print axioms GeneralMultibrot.isCompact_multibrotSet_of_two_le
#print axioms GeneralMultibrot.multibrot_zero_locallyConnected
#print axioms GeneralMultibrot.multibrot_one_locallyConnected
#print axioms GeneralMultibrot.multibrotSet_eq_nonescape
#print axioms GeneralMultibrot.localConnectivity_allDegrees_iff
