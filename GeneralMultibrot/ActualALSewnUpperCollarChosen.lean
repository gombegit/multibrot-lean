/- Recovery shim: preserve chosen actual radius, enlargement and
literal physical strip projection, not merely an arbitrary collar. -/
module
public import GeneralMultibrot.ActualALSewnUpperCollarGeometry
@[expose] public section
namespace GeneralMultibrot.ActualALSewnUpperCollarChosen
export GeneralMultibrot.ActualALSewnUpperCollarGeometry
  (actual_upper_collars_chosen_core)
open GeneralMultibrot.ActualALSewnUpperCollarGeometry
-- Keep the original exported name, with the exact chosen-chart theorem type.
alias actual_upper_collars_chosen := actual_upper_collars_chosen_core
end GeneralMultibrot.ActualALSewnUpperCollarChosen
