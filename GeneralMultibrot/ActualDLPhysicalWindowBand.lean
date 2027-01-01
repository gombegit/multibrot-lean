/- Exact DL6.3 actual marked real-cover window. The degree and the
same target ordinary return anchor calibrate all true sector marks.
The bound covers every real label in the whole interval and true
terminal physical endpoints, not merely integer marker samples. -/
module
public import GeneralMultibrot.ActualDLPhysicalWindowOrder
public import GeneralMultibrot.ActualDLIntegerWindowBand
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalWindowOrder
open GeneralMultibrot.ActualDLIntegerWindowBand GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLPhysicalWindowBand
set_option maxHeartbeats 2300000

/-- The actual return covering carries every genuine outside sector
marker to the same target mark. Its normalized bounded real band
then lies wholly behind the selected true physical window. -/
theorem actual_physical_window_from_return_markers {d D M:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (hM:0<M)(hMD:2*M<D)
    {K L Y Y':Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {φ θ φ' θ' P₀ Q₀ F T:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair L φ' θ')
    (hY:Y⊆Kᶜ)(A:AF Y (𝓝ˢ K) P₀ h)
    (R:ReflectedOrdinaryEnd θ P₀ h)(R':ReflectedOrdinaryEnd θ' Q₀ k)
    (hTm:MapsTo T (S h) (S k))(hTe:∀z∈S h,Q₀ (T z)=F (P₀ z))
    {b:ℝ→ℝ}(hb:StrictMono b)(hbP:∀x,b (x+1)=b x+(D:ℝ))
    (hTlim:∀x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (P:Fin D→RaySector hd c)(W:RaySector hd c)
    (hPI:Injective (fun i=>(P i).x))(hP:∀i,(P i).x∈K∧Disjoint K (P i).reg∧closure (P i).reg∩K={(P i).x})
    (hPW:∀i,(P i).x≠W.x)(hW:W.x∈K)(hMat:(K∩W.reg).Nonempty∧(K∩W.opp.reg).Nonempty)
    (hAO:StrictMono (fun i=>(P i).A))(hA1:∀i,(P i).A<(P ⟨0,by omega⟩).A+1)
    (hRight:(P ⟨M,by omega⟩).A<W.B)(hLeft:W.A+1<(P ⟨D-M,by omega⟩).A)
    {q':ℂ}
    (hNear:∀i,∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c (P i).A (P i).x t∈Y)
    (hTarget:∀i,Tendsto (θ'∘F∘completedRay hd c (P i).A (P i).x) (𝓝[>] 0) (𝓝 q')):
    ∃a:ℝ,Tendsto (θ∘completedRay hd c (P ⟨0,by omega⟩).A (P ⟨0,by omega⟩).x) (𝓝[>] 0) (𝓝 (R.axisPhase a))∧
      q'=R'.axisPhase (b a)∧∀x:ℝ,|b x-b a|≤M→
      ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈W.reg:=by
  let i₀:Fin D:=⟨0,by omega⟩
  obtain ⟨B,l,r,U,V,hBm,hB1,hBR,hRL,hLB,hLim,hUV,hCov,hComp,hU0,hU⟩:=
    actual_physical_window_order hc hM hMD hK hKG E P W hPI hP hPW hW hMat hAO hA1 hRight hLeft
  obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere (norm_phaseAngle (B i₀))
  have hRet:∀i x,R.axisPhase x=phaseAngle (B i)→q'=R'.axisPhase (b x):=by
    intro i x hx
    exact actual_ray_intrinsic_mark_cover_transport (Y':=Y') E E' hY A R R' hTm hTe hTlim
      x (hNear i) (hx.symm ▸ hLim i) (hTarget i)
  have hAret:=hRet i₀ a ha
  have hMarks:∀i x,R.axisPhase x=phaseAngle (B i)→∃j:ℤ,b a-b x=j:=by
    intro i x hx
    obtain ⟨j,hj⟩:=R'.axisPhase_fibers.1 (hAret.symm.trans (hRet i x hx))
    exact ⟨-j,by rw[hj];push_cast;ring⟩
  refine ⟨a,ha.symm ▸ hLim i₀,hAret,?_⟩
  intro x hx w hw hExt
  exact hU _ (actual_integer_band_in_window hM hMD R B hBm hB1 hBR hRL hLB hUV hCov hComp hU0 ha hb hbP hMarks x hx) w hw hExt

/-- A physical terminal endpoint with bounded return label really
belongs to the CLOSED window. No assumption of a global radial
boundary extension is involved. -/
theorem actual_window_terminal_closed {θ φ:ℂ→ℂ}{p q:ℂ}{U:Set ℂ}
    {γ:ℝ→ℂ}(hγ:Tendsto γ (𝓝[>] 0) (𝓝 p))
    (hOrd:Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q))
    (hInv:∀ᶠ t in 𝓝[>] (0:ℝ),φ (θ (γ t))=γ t)
    (hExt:∀ᶠ t in 𝓝[>] (0:ℝ),θ (γ t)∈exterior)
    (hWin:∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U):
    p∈closure U:=by
  apply isClosed_closure.mem_of_tendsto hγ
  filter_upwards [hInv,hWin _ hOrd hExt] with t he ht
  exact subset_closure (he ▸ ht)

end GeneralMultibrot.ActualDLPhysicalWindowBand
