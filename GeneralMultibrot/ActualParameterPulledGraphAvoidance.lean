/- Genuine diagonal avoidance of every finite pulled dynamic graph
inside the corresponding physical parameter puzzle piece. Escaping
parameters use exact high Böttcher coordinates; connected-Julia
parameters at a landing would be actual postcritically finite,
and their same pulled phase is a true landing parameter cut. -/
module
public import GeneralMultibrot.ActualParameterInitialGraph
public import GeneralMultibrot.PostcriticalPhaseCorrespondence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.PostcriticalPhaseCorrespondence
namespace GeneralMultibrot.ActualParameterPulledGraphAvoidance
set_option maxHeartbeats 2400000

/-- Any actual normalized exterior chart gives the same positive ray. -/
theorem actual_parameter_rayPt_eq_canonical {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {u:ℂ}(hu:‖u‖=1){t:ℝ}(ht:0<t):
    ParameterRaysCore.rayPt (canonicalExteriorData d hd) u t=ParameterRaysCore.rayPt E u t:=by
  let E₀:=canonicalExteriorData d hd
  have hs₀:ParameterRaysCore.rayPt E₀ u t∈E.chart.source:=by
    rw [E.source_eq]
    exact ParameterRaysCore.rayPt_not_mem hd E₀ hu ht
  have hs₁:ParameterRaysCore.rayPt E u t∈E.chart.source:=by
    rw [E.source_eq]
    exact ParameterRaysCore.rayPt_not_mem hd E hu ht
  apply E.chart.injOn hs₀ hs₁
  rw [hE,←canonicalExteriorData_eq d hd,ParameterRaysCore.chart_rayPt hd E₀ hu ht,
    ParameterRaysCore.chart_rayPt hd E hu ht]

/-- The physical critical value itself avoids every pulled dynamic cut
of depth j≤n on the corresponding true parameter component. -/
theorem actual_parameter_pulled_graph_avoidance {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)(hAn:A.Nonempty)
    (hF:MapsTo (fun z:ℂ=>z^d) A A)
    {a:ℂ}{R:ℝ}(hR:0<R){Y:ℂ→ℂ}
    (hY:∀c∈parameterPiece E A (R/(d:ℝ)) a 0,ExactPeriodicPoint d c (Y c) 1)
    (hLand:∀u∈A,∀c∈parameterPiece E A (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y c)))
    {n j:ℕ}(hj:j≤n){c:ℂ}(hc:c∈parameterPiece E A (R/(d:ℝ)) a n):
    c∉pulledGraph hd A q R Y c j:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let C:=globalChart d hd
  let z:=orbitPoint d c c j
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hc0:c∈parameterPiece E A (R/(d:ℝ)) a 0:=
    actual_parameterPiece_antitone hd E hF (by positivity:0<R/(d:ℝ)) a (Nat.zero_le n) hc
  have hHeight:=actual_parameter_piece_critical_height hd E hR hc
  have hPow:0<(d:ℝ)^n:=by positivity
  have hPowLe:(d:ℝ)^j≤(d:ℝ)^n:=pow_le_pow_right₀ hdR.le hj
  have hDiag:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  have hzG:greenPotential d c z=(d:ℝ)^j*greenPotential d c c:=
    greenPotential_iterate d hd c c j
  have hzHigh:greenPotential d c z<R:=by
    rw [hzG]
    calc
      _≤(d:ℝ)^n*greenPotential d c c:=mul_le_mul_of_nonneg_right hPowLe (greenPotential_nonneg d hd c c)
      _<R:=by
        have h:((d:ℝ)^n)*greenPotential d c c<((d:ℝ)^n)*(R/(d:ℝ)^n):=
          mul_lt_mul_of_pos_left hHeight hPow
        rwa [mul_div_cancel₀ _ hPow.ne'] at h
  have hPulled:Monotone (fun m:ℕ=>pulledPhases d m A):=
    monotone_nat_of_le_succ fun m=>pulledPhases_forward_nested (d:=d) (n:=m) hF
  have hCut:c∉paramCuts E (pulledPhases d n A):=
    (connectedComponentIn_subset _ _ hc).2
  have hFix:criticalIter d c (Y c)=Y c:=by
    simpa [orbitPoint] using (hY c hc0).periodic.2
  have hYG:greenPotential d c (Y c)=0:=by
    have hG:=greenPotential_step d hd c (Y c)
    rw [hFix] at hG
    have hN:=greenPotential_nonneg d hd c (Y c)
    nlinarith [mul_nonneg (sub_nonneg.mpr hdR.le) hN]
  intro h
  change z∈initialGraph hd A q R Y c at h
  rcases h with hHigh|h
  · exact (not_le_of_gt hzHigh) hHigh
  rcases h with hMark|⟨u,hu,t,ht,he⟩
  · have hEq:z=Y c:=mem_singleton_iff.1 hMark
    have hMc:c∈multibrotSet d:=by
      by_contra hOut
      have h0:=greenPotential_pos_of_not_mem hd hOut
      have hPos:0<greenPotential d c z:=by rw [hzG,hDiag];positivity
      rw [hEq,hYG] at hPos
      exact (lt_irrefl _ hPos)
    have hPcf:∃ k l:ℕ,k<l∧orbitPoint d c c k=orbitPoint d c c l:=by
      refine ⟨j,j+1,by omega,?_⟩
      have he:orbitPoint d c c j=Y c:=hEq
      change orbitPoint d c c j=orbitPoint d c c (j+1)
      rw [orbitPoint_succ,he]
      exact hFix.symm
    obtain ⟨u,hu⟩:=hAn
    have huN:‖u‖=1:=(hA hu).1
    have hL:=hLand u hu c hc0
    have hAt:actualPeriodicRay d χ c u q=DynamicalRays.rayPt χ c u:=by
      funext s
      unfold actualPeriodicRay
      rw [dif_pos hMc]
    change Tendsto (actualPeriodicRay d χ c u q) (𝓝[>]0) (𝓝 (Y c)) at hL
    rw [hAt,←hEq] at hL
    have hZ:z∈completeRaySet hd c A:=⟨u,hu,Or.inr hL⟩
    have hPre:c∈completeRaySet hd c (pulledPhases d j A):=by
      rw [←completeRaySet_preimage_exact hd hMc (fun u hu=>(hA hu).1) j]
      exact hZ
    obtain ⟨v,hv,⟨s,hs,he⟩|hvLand⟩:=hPre
    · have hG:=ray_green hd C hMc hv.1 hs
      change greenPotential d c (DynamicalRays.rayPt χ c v s)=s at hG
      rw [he,hDiag,greenPotential_zero_of_mem hd hMc,mul_zero] at hG
      linarith
    · have hVph: (v^(d^j))^(d^q)=v^(d^j):=(pulledPhases_eventual hA hv).2
      have hPar: Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) v) (𝓝[>]0) (𝓝 c):=
        (postcritical_phase_correspondence hd hq hMc hv.1 hVph hPcf).2 hvLand
      have hParE:Tendsto (ParameterRaysCore.rayPt E v) (𝓝[>]0) (𝓝 c):=by
        apply hPar.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact actual_parameter_rayPt_eq_canonical hd E hE hv.1 hs
      exact hCut (mem_iUnion₂.2 ⟨v,hPulled hj hv,Or.inl (paramLanding_eq hParE).symm⟩)
  · have huN:‖u‖=1:=(hA hu).1
    have huPer:u^(d^q)=u:=by simpa using (hA hu).2
    have huAllow:PhaseAllowed d φ c u:=
      actual_parameter_piece_phase_allowed hd E hE hF hc0 ⟨huN,by simpa using hu⟩
    have hRG:=actualPeriodicRay_green hd C huN hq huPer huAllow ht
    change actualPeriodicRay d χ c u q t=z at he
    rw [he] at hRG
    have hOut:c∉multibrotSet d:=by
      intro hMc
      rw [hzG,hDiag,greenPotential_zero_of_mem hd hMc,mul_zero,mul_zero] at hRG
      linarith
    have hG0:=greenPotential_pos_of_not_mem hd hOut
    have hTG:greenPotential d c 0<greenPotential d c c:=by rw [hDiag];nlinarith
    have hTj:greenPotential d c c≤(d:ℝ)^j*greenPotential d c c:=by
      conv_lhs => rw [←one_mul (greenPotential d c c)]
      exact mul_le_mul_of_nonneg_right (one_le_pow₀ hdR.le) (greenPotential_nonneg d hd c c)
    have htG:greenPotential d c 0<t:=hTG.trans_le (hTj.trans (hzG.symm.trans hRG).le)
    have hHighRay:=actualPeriodicRay_eq_high hd C huN hq huPer huAllow htG
    change actualPeriodicRay d χ c u q t=DynamicalRays.rayPt χ c u t at hHighRay
    have hRz:DynamicalRays.rayPt χ c u t=z:=hHighRay.symm.trans he
    let v:=globalPhi d hd c c/(Real.exp (greenPotential d c c):ℂ)
    have hvN:‖v‖=1:=by
      have hDom:(c,c)∈dynamicalDomain d:=hTG
      have hNorm:=C.phi_norm (c,c) hDom
      rw [show v=globalPhi d hd c c/(Real.exp (greenPotential d c c):ℂ) from rfl,
        norm_div,show ‖globalPhi d hd c c‖=Real.exp (greenPotential d c c) from hNorm,
        Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']
    have hvP:c∈phaseParameters d φ v:=by
      refine ⟨hOut,?_⟩
      change globalPhi d hd c c=(Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*v
      rw [←hDiag]
      dsimp [v]
      field_simp [ofReal_ne_zero.2 (Real.exp_pos _).ne']
    have hCr:DynamicalRays.rayPt χ c v (greenPotential d c c)=c:=by
      have :=phase_parameter_on_ray hd C hvN hvP
      rw [←hDiag] at this
      exact this.symm
    have hIter:=map_iterate_ray_any hd C hvN hTG j
    change orbitPoint d c (DynamicalRays.rayPt χ c v (greenPotential d c c)) j=
      DynamicalRays.rayPt χ c (v^(d^j)) ((d:ℝ)^j*greenPotential d c c) at hIter
    rw [hCr,←hzG,hRG] at hIter
    have hPhE:=congrArg (fun w=>globalPhi d hd c w) (hRz.trans hIter)
    rw [show globalPhi d hd c (DynamicalRays.rayPt χ c u t)=(Real.exp t:ℂ)*u from ray_phi_any C huN htG,
      show globalPhi d hd c (DynamicalRays.rayPt χ c (v^(d^j)) t)=(Real.exp t:ℂ)*v^(d^j) from
        ray_phi_any C (by rw [norm_pow,hvN,one_pow]) htG] at hPhE
    have hPh:u=v^(d^j):=mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hPhE
    have hvJ:v∈pulledPhases d j A:=⟨hvN,hPh ▸ hu⟩
    have hvAllow:=actual_parameter_piece_phase_allowed hd E hE hF hc (hPulled hj hvJ)
    exact hvAllow 0 (by simpa using hvP)

end GeneralMultibrot.ActualParameterPulledGraphAvoidance
