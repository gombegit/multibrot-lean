module
public import GeneralMultibrot

#check GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le
#print axioms GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le

/-- Check the final imported theorem against the literal set of bounded critical orbits. -/
public theorem all_multibrot_sets_locally_connected (d : ℕ) (hd : 2 ≤ d) :
    LocallyConnectedSpace
      ({c : ℂ | Bornology.IsBounded
        (Set.range (fun n : ℕ => ((fun z : ℂ => z ^ d + c)^[n]) (0 : ℂ)))} : Set ℂ) :=
  GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le hd

#print axioms all_multibrot_sets_locally_connected
