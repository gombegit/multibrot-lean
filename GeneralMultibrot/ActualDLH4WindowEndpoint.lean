/- The real H4 centered band is a physical terminal point behind
the actual window. A true local completed access is the same one
selected by the original essential middle, and the whole original
return mark square preserves its bounded integer displacement.
The zero-bin reference can use ANY integer lift of its genuine
ordinary direction (translation does not change the band). -/
module
public import GeneralMultibrot.ActualDLH4TerminalMark
public import GeneralMultibrot.ActualDLPhysicalExactWindowBand

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLPhysicalWindowBand GeneralMultibrot.ExteriorWinding
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- The actual whole-window band is independent of which real
integer lift of the same PHYSICAL zero-bin ordinary direction
was selected. This does not identify independent circular phases
for the two reference accesses of the original H4 class. -/
theorem actual_window_band_shift_anchor {U X V K W:Set ℂ}
    (A:RingCoordinates U X)(B:RingCoordinates V K)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h){F:ℂ→ℂ}{D M:ℕ}
    (R:ActualWaveReturnCover A B F D){a b:ℝ}
    (hab:RA.axisPhase a=RA.axisPhase b)
    (hWin:∀x:ℝ,|R.ν x-R.ν a|≤M→∀w:ℝ→ℂ,
      Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W):
    ∀x:ℝ,|R.ν x-R.ν b|≤M→∀w:ℝ→ℂ,
      Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W:=by
  obtain ⟨n,hn⟩:=RA.axisPhase_fibers.mp hab
  intro x hx w hw hExt
  let y:ℝ:=x-(n:ℝ)
  have hY:x=y+n:=by dsimp [y];ring
  have he:RA.axisPhase y=RA.axisPhase x:=RA.axisPhase_fibers.mpr ⟨n,hY⟩
  have hEq:R.ν x-R.ν b=R.ν y-R.ν a:=by
    rw [hY,hn,actual_real_return_integer_period R.νp,actual_real_return_integer_period R.νp]
    ring
  rw [hEq] at hx
  exact hWin y hx w (he.symm ▸ hw) hExt

/-- Actual selected H4 terminal lower mark in the centered global
real return band implies that its literal physical endpoint is
in the true CLOSED window. The local/ global return square is
used to cancel the exact common integer offset. -/
theorem actual_H4_terminal_in_closed_window {U X V K Y W:Set ℂ}{N:Filter ℂ}
    (A:RingCoordinates U X)(B:RingCoordinates V K)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {P Q rho sigma F f:ℂ→ℂ}{h k:ℝ}(HT:AF Y N Q k)
    (Es:EndTransport A.P P rho A.h h)(Et:EndTransport B.P Q sigma B.h k)
    (C:MarkedCoverIso P Q F h k){D M:ℕ}(R:ActualWaveReturnCover A B f D)
    (hComm:∀z∈U\X,F (rho z)=sigma (f z))
    {a:ℝ}(hWin:∀x:ℝ,|R.ν x-R.ν a|≤M→∀w:ℝ→ℂ,
      Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W)
    {y z:ℂ}(Γ:Path y z)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\X)
    {x u:ℝ}(hLower:Es.k x=u)
    (hOrd:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)))
    (hBand:|C.b u-C.b (Es.k a)|≤M):y∈closure W:=by
  obtain ⟨j,hj⟩:=actual_H4_local_global_return_marks (Y:=Y) (N:=N) A B HT Es Et C R hComm
  have hx:|R.ν x-R.ν a|≤M:=actual_H4_centered_local_return_band Et.km Et.kp hj x a M (hLower.symm ▸ hBand)
  have hLim:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 y):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,Γ.extend t∈Xᶜ:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hΓ _ ⟨ht.1,ht.2⟩).2
  exact actual_window_terminal_closed hLim hOrd
    (hEv.mono (fun t ht=>A.exteriorPair.right _ ht))
    (hEv.mono (fun t ht=>A.exteriorPair.theta_maps ht)) (hWin x hx)

end GeneralMultibrot.ActualDLRealAttachment
