/- Actual AL6.5 state-level partial gate access. All source marked
geometry and capture of the correct new periodic petal are derived
from the actual recursive CellSystem and genuine next nested return.
Only the chosen true target access and its avoidance of the finite
postcritical values during positive time are supplied. -/
module
public import GeneralMultibrot.ActualALPartialPeriodicPetalCapture
public import GeneralMultibrot.ActualALRawTailFromMarkedDegree
public import GeneralMultibrot.ActualALPartialGateLift
public import GeneralMultibrot.ActualPhaseAGatesFromNextReturn

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualPhaseAPartialSource
open GeneralMultibrot.ActualPhaseAGatesFromNextReturn GeneralMultibrot.ActualALPartialGateLift
open GeneralMultibrot.ActualALPartialPeriodicPetalCapture GeneralMultibrot.ActualALRawTailFromMarkedDegree
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALStatePartialGateLift
set_option maxHeartbeats 3500000

/-- Exact earlier-critical exclusion in EVERY genuine raw state,
obtained from the actual marked boundary cardinal d. -/
theorem actual_state_raw_zero_free {d p:ℕ}(hd:2≤d){c:ℂ}(hc:c∈RepellingInfinite d)
    {H:ℝ}(hH:0<H){X:Set ℂ}(L:LittleReturn d c p)(O:ReturnGeom L)(S:CellSystem hd c H L X):
    let V:=sectorBelow hd c S.A S.B H S.y
    TauCeti.IsJordanDomain V∧
    c∈V∧
    ∀i:Fin p,
      (criticalIter d c)^[p-i.val] ((criticalIter d c)^[i.val+1] 0)∈V∧
      S.W i=connectedComponentIn (((criticalIter d c)^[p-i.val])⁻¹' V) ((criticalIter d c)^[i.val+1] 0)∧
      ∀z∈S.W i,∀j<p-i.val-1,(criticalIter d c)^[j] z≠0:=by
  intro V
  let f:=criticalIter d c
  have hA:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 S.y):=by simp only [physicalStrip_eq_angle_ray];exact S.gap.1
  have hB:Tendsto (fun t=>physicalStrip hd c (t,S.B)) (𝓝[>] 0) (𝓝 S.y):=by simp only [physicalStrip_eq_angle_ray];exact S.gap.2.1
  have hJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc.1 hH S.gap.2.2.1 S.gapWidth hA hB
  have hVf:IsPreconnected Vᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier hJ.isOpen hJ.isJordanCurve_frontier.isConnected.isPreconnected
  have hCV:c∈V:=by
    refine ⟨S.valueIn,?_⟩
    have hCrit:c∈filledJuliaSet d c:=by
      have hz:(0:ℂ)∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).1 hc.1
      have e:f 0=c:=criticalIter_zero (by omega:0<d) c
      exact e ▸ ((show MapsTo f (filledJuliaSet d c) (filledJuliaSet d c) from fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz) hz)
    have h0:greenPotential d c c=0:=(mem_filledJuliaSet_iff_green hd).1 hCrit
    simpa [h0] using hH
  refine ⟨hJ,hCV,?_⟩
  intro i
  let a:=f^[i.val+1] 0
  let m:=p-i.val
  let F:=f^[m]
  have hm:0<m:=by dsimp[m];have hi:=i.isLt;omega
  have hW:S.W i=connectedComponentIn (F⁻¹' V) a:=by rw [S.WExact i];rfl
  have haC:a∈f^[i.val+1] '' littleFill L:=mem_image_of_mem _ O.zero
  have haW:S.W i≠∅:=Set.Nonempty.ne_empty (Set.Nonempty.of_closure ⟨a,(S.marks i).filled_capture haC⟩)
  have haV:F a∈V:=by
    have hne:(connectedComponentIn (F⁻¹' V) a).Nonempty:=Set.nonempty_iff_ne_empty.2 (hW ▸ haW)
    have he:a∈F⁻¹' V:=connectedComponentIn_nonempty_iff.1 hne
    exact he
  have hBoundary:range (S.marks i).x={z|z∈closure (S.W i)∧F z=S.y}:=by
    refine (S.marks i).boundary_fiber.trans ?_
    change {z:ℂ|z∈closure (S.W i)∧f^[S.m i] z=S.y}={z:ℂ|z∈closure (S.W i)∧f^[p-i.val] z=S.y}
    rw [S.mExact i]
  have hX(i₀:Fin d):(S.marks i).x i₀∈closure (S.W i)∧F ((S.marks i).x i₀)=S.y:=by
    have e:(S.marks i).x i₀∈range (S.marks i).x:=mem_range_self _
    rw [hBoundary] at e;exact e
  let j₀:Fin d:=⟨0,by omega⟩
  have hYcl:S.y∈closure V:=by
    have h:=hX j₀
    have hM:MapsTo F (S.W i) V:=by rw [hW];exact connectedComponentIn_subset _ _
    rw [←h.2]
    exact closure_mono hM.image_subset (image_closure_subset_closure_image (return_continuous d c m) ⟨_,h.1,rfl⟩)
  have hReg:S.y∉criticalValueSet d c m:=by
    have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) S.per.1
      (by simpa only [orbitPoint,iterate_zero,id_eq] using S.per.periodic.2)
    exact not_mem_criticalValueSet_iff.2 (fun j _ _ he=>hNo j he.symm)
  let e:Fin d≃{z:ℂ // z∈closure (S.W i)∧F z=S.y}:=
    Equiv.ofBijective (fun j=>⟨(S.marks i).x j,hX j⟩) (by
      refine ⟨fun u v he=>(S.marks i).injective_x (congrArg Subtype.val he),?_⟩
      intro z
      have hz:z.val∈range (S.marks i).x:=hBoundary.symm ▸ z.2
      obtain ⟨j,hj⟩:=hz
      exact ⟨j,Subtype.ext hj⟩)
  have hCard:Nat.card {z:ℂ // z∈closure (connectedComponentIn (F⁻¹' V) a)∧F z=S.y}=d:=by
    rw [←hW]
    exact (Nat.card_congr e).symm.trans (Nat.card_fin d)
  have hAvoid:=actual_raw_tail_no_earlier_zero_from_marked_degree hd hm hJ.isOpen hJ.isConnected.isPreconnected hJ.isBounded hVf
    hCV haV hYcl hReg hJ.isPreconnectedApproachAt hCard
  exact ⟨haV,hW,hW.symm ▸ hAvoid⟩

/-- The actual precursor periodic petal in partial source i is among
the old phase fill, using the exact old return invariance. -/
theorem actual_state_precursor_capture {d p q:ℕ}(hd:2≤d){c:ℂ}{H:ℝ}{X:Set ℂ}
    (hq:2≤q)(Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(S:CellSystem hd c H Lold X)
    (hSub:littleFill Lnew⊆littleFill Lold)(i:Fin p):
    (criticalIter d c)^[p*q-(p-i.val)+1] '' littleFill Lnew⊆closure (S.W i):=by
  let f:=criticalIter d c
  have hp:0<p:=by have h:=i.isLt;omega
  have he:p*q-(p-i.val)+1=(i.val+1)+p*(q-1):=by
    rw [Nat.mul_sub,Nat.mul_one]
    have hMul:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
    have hi:=i.isLt
    omega
  rintro z ⟨w,hw,rfl⟩
  apply (S.marks i).filled_capture
  rw [he,iterate_add_apply,iterate_mul]
  exact mem_image_of_mem _ ((show MapsTo (f^[p]) (littleFill Lold) (littleFill Lold) from fun z hz=>littleFill_return_invariant Lold hz).iterate (q-1) (hSub hw))

/-- True target access, pulled back through the prescribed partial
iterate into EVERY old host gate, ending in the precise new periodic
precursor petal and nowhere outside it. All marked raw states and
earlier critical exclusions are actual results, not new hypotheses. -/
theorem actual_state_periodic_partial_gate_access {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a b:ℂ}(hc:c∈RepellingInfinite d)(hPer:ExactPeriodicPoint d c b p)
    {H:ℝ}(hH:0<H){X:Set ℂ}(Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (Lc:LittleReturn d a q)(O:ReturnGeom Lold)(N:ReturnGeom Lnew)(S:CellSystem hd c H Lold X)
    (hSub:littleFill Lnew⊆littleFill Lold)(hb:b∈littleFill Lnew)
    {J:ℂ→ℂ}{V₀:Set ℂ}(T:HybridGeom (a:=a) Lold J V₀)(hChildImg:J '' littleFill Lnew=littleFill Lc)
    {u v:ℝ}(hu:u∈landingAngles d hd c b)(hv:v∈landingAngles d hd c b)(hNe:phaseAngle u≠phaseAngle v)
    (huP:(phaseAngle u)^(d^(p*q))=phaseAngle u)
    (huM:∀k:ℕ,0<k→(phaseAngle u)^(d^k)=phaseAngle u→p*q≤k)
    (i:Fin p)(g:↥(gatePairs hd c X (cell d hd c X H (S.sample i)) H))
    {p₀:ℂ}{θ:ℝ}(hθ:θ∈Ioo S.A S.B)
    (γ:Path p₀ (physicalStrip hd c (H,θ)))
    (hp₀:p₀∈criticalIter d c '' littleFill Lnew)(hpV:p₀∈sectorBelow hd c S.A S.B H S.y)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈sectorBelow hd c S.A S.B H S.y)
    (hAvoid:∀t:I,0<t→γ t∉criticalValueSet d c (p-i.val)):
    ∃θ'∈Ioo g.1.1 g.1.2,∃p',∃β:Path p' (physicalStrip hd c (H/(d:ℝ)^(p-i.val),θ')),
      (∀t:I,(criticalIter d c)^[p-i.val] (β t)=γ t)∧
      p'∈(criticalIter d c)^[p*q-(p-i.val)+1] '' littleFill Lnew∧
      (∀t∈Ioo (0:I) 1,β t∈S.W i)∧
      (∀t∈Ioo (0:I) 1,β t∈cell d hd c X H (S.sample i))∧
      (Injective γ→Injective β):=by
  let m:=p-i.val
  have hm:0<m:=by dsimp[m];have hi:=i.isLt;omega
  have hpq:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
  have hmn:m≤p*q:=(Nat.sub_le p i.val).trans hpq
  have hnp:0<p*q:=Nat.mul_pos hPer.1 (by omega)
  obtain ⟨hJ,hCV,hOld⟩:=actual_state_raw_zero_free hd hc hH Lold O S
  obtain ⟨ha,hW,hTail⟩:=hOld i
  obtain ⟨G,hHost⟩:=actual_state_marked_partial_source hd hc hH Lold O S
  obtain ⟨P,Q,hPG,hQG,hQP,hGap,hR⟩:=actual_state_all_partial_gates hd hq hc hPer hH Lold Lnew Lc O N S hSub hb T hChildImg
    hu hv hNe huP huM i g
  obtain ⟨θ',hθ',p',β,hF,hClose,hInside,hInj⟩:=
    actual_AL_lift_partial_gate_access hd hc.1 hH G S.gapWidth S.gap.1 S.gap.2.1 hGap hW hR hθ γ hγ hAvoid
  have hFilled:=actual_state_precursor_capture hd hq Lold Lnew O S hSub i
  have hP':p'∈(criticalIter d c)^[p*q-m+1] '' littleFill Lnew:=by
    apply actual_AL_partial_periodic_petal_capture hd hnp hm hmn Lnew N hJ.isOpen hJ.isBounded
      (TauCeti.isPreconnected_compl_of_isPreconnected_frontier hJ.isOpen hJ.isJordanCurve_frontier.isConnected.isPreconnected)
      ha hW hTail hFilled hp₀ hpV hClose
    simpa only [β.source,γ.source] using hF 0
  exact ⟨θ',⟨hPG.trans_lt hθ'.1,hθ'.2.trans_le hQG⟩,p',β,hF,hP',hInside,
    fun t ht=>hHost i (hInside t ht),hInj⟩

end GeneralMultibrot.ActualALStatePartialGateLift
