/-
The full connected polynomial dynamics has a genuine period-one
tracked polynomial-like equipotential restriction. Thus initial
mixed primitive/satellite selection uses exactly the same theorem
as every later renormalization; no artificial initial combinatorics.
-/
module
public import GeneralMultibrot.ActualPairedPrimitiveLift
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.CanonicalActualOuterGreenFilter

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer GeneralMultibrot.ActualSatelliteMarkedIntersections
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualGlobalInitialTracked
set_option maxHeartbeats 4000000

theorem actual_global_period_one_tracked {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d):
    ∃T:TrackedReturn d hd c 1,littleFill T.L=filledJuliaSet d c:=by
  let G:=greenPotential d c
  let V:={z:ℂ|G z < 1}
  let U:={z:ℂ|G z < 1/(d:ℝ)}
  let f:=criticalIter d c
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1 < d by omega)
  have hd0:0<(d:ℝ):=zero_lt_one.trans hdR
  have hH:0 < 1/(d:ℝ):=by positivity
  obtain ⟨hVo,hVsc,hVb⟩:=actual_green_sublevel_properties hd hc one_pos
  obtain ⟨hUo,hUsc,hUb⟩:=actual_green_sublevel_properties hd hc hH
  have hUc:IsPreconnected U:=(IsSimplyConnected.isPathConnected hUsc).isConnected.isPreconnected
  have hVc:IsPreconnected V:=(IsSimplyConnected.isPathConnected hVsc).isConnected.isPreconnected
  have hVf:IsPreconnected Vᶜ:=by
    have e:Vᶜ={z:ℂ|G z∈Ici (1:ℝ)}:=by ext z;simp [V,not_lt]
    rw [e]
    exact (connected_positive_green_interval hd hc isConnected_Ici (fun t ht=>one_pos.trans_le ht)).isPreconnected
  have hGC:Continuous G:=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hComp:IsCompact (closure U):=Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hClU:closure U⊆V:=by
    have hCl:closure U⊆{z:ℂ|G z≤1/(d:ℝ)}:=
      closure_minimal (fun z hz=>le_of_lt (show G z < 1/(d:ℝ) from hz)) (isClosed_le hGC continuous_const)
    intro z hz
    exact (hCl hz).trans_lt ((div_lt_one hd0).2 hdR)
  have hPre:U=f ⁻¹' V:=by
    ext z
    change greenPotential d c z < 1/(d:ℝ)↔greenPotential d c (criticalIter d c z) < 1
    rw [greenPotential_step d hd c z,lt_div_iff₀ hd0]
    simp only [mul_comm]
  have hMaps:MapsTo f U V:=by rw [hPre];exact fun z hz=>hz
  have hFront(z:ℂ)(hz:z∈frontier U):f z∉V:=by
    rw [actual_green_frontier_level hd hc hH] at hz
    change ¬greenPotential d c (criticalIter d c z) < 1
    rw [greenPotential_step d hd c z,show greenPotential d c z=1/(d:ℝ) from hz]
    rw [mul_one_div_cancel hd0.ne']
    exact lt_irrefl _
  have hReg(z:ℂ)(hz:z∈U)(hne:z≠0):deriv f z≠0:=by
    rw [(hasDerivAt_criticalIter d c z).deriv]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hne)
  let L:LittleReturn d c 1:=⟨U,V,hUo,hVo,hComp,hClU,by simpa only [iterate_one] using hMaps,
    by simpa only [iterate_one] using hFront,by simpa only [iterate_one] using hReg⟩
  have hEq:littleFill L=filledJuliaSet d c:=by
    apply subset_antisymm
    · intro z hz
      exact littleCycle_subset_filled one_pos L (mem_littleCycle.2 ⟨0,one_pos,z,hz,by simp⟩)
    · intro z hz j
      change ((f^[1])^[j] z)∈U
      rw [iterate_one]
      have hGz:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hz
      change greenPotential d c ((criticalIter d c)^[j] z) < 1/(d:ℝ)
      rw [greenPotential_iterate d hd c z j,hGz,mul_zero]
      exact hH
  have h0K:(0:ℂ)∈littleFill L:=by
    rw [hEq]
    exact (mem_multibrotSet_iff_zero_mem_filled d c).1 hc
  have h0U:0∈U:=littleFill_subset_U L h0K
  have hUEq:L.U=connectedComponentIn (((criticalIter d c)^[1]) ⁻¹' L.V) 0:=by
    change U=connectedComponentIn (f ⁻¹' V) 0
    rw [←hPre]
    exact subset_antisymm (hUc.subset_connectedComponentIn h0U subset_rfl) (connectedComponentIn_subset _ _)
  have hSkip:∀z∈L.U,∀i:ℕ,0 < i→i < 1→(criticalIter d c)^[i] z≠0:=by intro z hz i hi hilt;omega
  have hMark:markedIntersectionInvariant hd c 1 (littleFill L):=by intro i hi hilt;omega
  exact ⟨⟨L,hUEq,hVc,hVb,hVf,hSkip,h0K,hMark⟩,hEq⟩

/-- The actual global period-one pair is already a strong tracked
return pair, not an extra marked-chart premise. -/
theorem actual_global_strong_initial {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d):
    ∃S:StrongPairedReturn d hd a b 1,
      littleFill S.base.left.L=filledJuliaSet d a∧littleFill S.base.right.L=filledJuliaSet d b:=by
  obtain ⟨Ta,hA⟩:=actual_global_period_one_tracked hd ha.1
  obtain ⟨Tb,hB⟩:=actual_global_period_one_tracked hd hb.1
  have hF:EventualMarkTransfer (n:=1) hd a b (littleFill Ta.L) (littleFill Tb.L):=by
    rw [hA,hB];exact actual_global_filled_eventualMarkTransfer hd hb
  have hBwd:EventualMarkTransfer (n:=1) hd b a (littleFill Tb.L) (littleFill Ta.L):=by
    rw [hA,hB];exact actual_global_filled_eventualMarkTransfer hd ha
  let P:PairedReturn d hd a b 1:=⟨one_pos,Ta,Tb,eventualMarkTransfer_periodic hF⟩
  exact ⟨⟨P,hF,hBwd⟩,hA,hB⟩

end GeneralMultibrot.ActualGlobalInitialTracked
