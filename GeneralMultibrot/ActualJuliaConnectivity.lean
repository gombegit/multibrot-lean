module

public import GeneralMultibrot.JuliaConnectivity
public import GeneralMultibrot.ActualDynamicalBoettcher

@[expose] public section

open Set Topology
namespace GeneralMultibrot

/-- For every actual unicritical polynomial with bounded critical orbit,
the filled Julia set and Julia boundary are connected, with no MLC or
parameter-plane topology assumptions. -/
theorem connected_filledJulia_and_boundary {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) :
    IsConnected (filledJuliaSet d c) ∧ IsConnected (frontier (filledJuliaSet d c)) :=
  JuliaConnectivity.connected_filled_and_julia_of_globalChart hd
    (ActualDynamicalBoettcher.globalChart d hd) hc

end GeneralMultibrot
