/- The calibrated ordinary raw-band sheet produces the actual disk
path with its forced initial deck correction. The returned selected
ray is low in the original small-hole strip, while the reference
side has an interior disk limit which fixes all intermediate lifts. -/
module
public import GeneralMultibrot.ActualRawBandCalibratedInverse
public import GeneralMultibrot.ActualPhysicalInverseIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_calibrated_raw_disk_paths {d n:ℕ}(hd:2≤d){c v:ℂ}
    (hc:c∈multibrotSet d){W Q K:Set ℂ}(A:RingCoordinates W Q)
    {α β U V:ℝ}{k:ℤ}(hαβ:α<β)
    (hU:(d:ℝ)^n*U=α+k)(hV:(d:ℝ)^n*V=β+k)
    (hAU:α≤U)(hVB:V≤β)
    {B:ℝ×ℝ→ℂ}(hBc:ContinuousOn B (Icc α β×ˢIoo 0 1))
    (hBm:MapsTo B (Icc α β×ˢIoo 0 1) (S A.h))
    (hBP:∀z∈Icc α β×ˢIoo 0 1,A.P (B z)=physicalStrip hd c (z.2,z.1))
    {p P:ℂ→ℂ}{h:ℝ}(M:ActualLiftedEnd p P h)
    {J R G:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J (S A.h))(hJm:MapsTo J (S A.h) (S h))
    (hJP:∀z∈S A.h,R (M.T' (J z))=A.P z)
    (hJp:∀z∈S A.h,J (z+1)=J z+1)
    (hRef:Tendsto (fun t:ℝ=>M.T' (J (B (α,t)))) (𝓝[>]0) (𝓝 0))
    (hLow:∀{ι:Type}{l:Filter ι}{u:ι→ℂ},(∀ᶠ i in l,u i∈S A.h)→
          (∀O∈𝓝ˢ K,∀ᶠ i in l,A.P (u i)∈O)→∀ε>0,∀ᶠ i in l,(J (u i)).im<ε)
    {j:ℤ}(hCal:∀z∈Icc α β×ˢIoo 0 1,
      G (M.T' (J (B z)+j))=M.T' (J (B ((z.1+k)/(d:ℝ)^n,z.2/(d:ℝ)^n))))
    {θ:ℝ}(hθ:θ∈Icc α β)(hVL:θ∈landingAngles d hd c v)(hv:v∈K):
    let D:ℝ:=(d:ℝ)^n
    let C:=Icc α β×ˢIoo 0 1
    let w:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
    let u:=fun z:ℝ×ℝ=>M.T' (J (B z)+j)
    let u₀:=M.T' (M.T 0+j)
    ContinuousOn u C∧MapsTo u C (ball 0 1)∧
      (∀z∈C,R (u z)=physicalStrip hd c (z.2,z.1))∧
      (∀z∈C,R (G (u z))=w z)∧
      u₀∈ball (0:ℂ) 1∧Tendsto (fun t:ℝ=>u (α,t)) (𝓝[>]0) (𝓝 u₀)∧
      Tendsto (fun t:ℝ=>(M.T (u (θ,t))).im) (𝓝[>]0) (𝓝 0)∧
      (∀z∈C,M.T (u z)=J (B z)+j):=by
  intro D C w u u₀
  have hD:0<D:=by dsimp[D];positivity
  have hD1:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hUV:U<V:=by
    apply lt_of_mul_lt_mul_left _ hD.le
    change (d:ℝ)^n*U<(d:ℝ)^n*V
    rw[hU,hV];linarith
  let g:ℝ×ℝ→ℝ×ℝ:=fun z=>((z.1+k)/D,z.2/D)
  have hg:MapsTo g C C:=by
    intro z hz
    have hLo:U≤(z.1+k)/D:=(le_div_iff₀ hD).2 (by rw[mul_comm U];change (d:ℝ)^n*U≤z.1+k;rw[hU];linarith[hz.1.1])
    have hHi:(z.1+k)/D≤V:=(div_le_iff₀ hD).2 (by rw[mul_comm V];change z.1+k≤(d:ℝ)^n*V;rw[hV];linarith[hz.1.2])
    exact ⟨⟨hAU.trans hLo,hHi.trans hVB⟩,⟨div_pos hz.2.1 hD,(div_lt_one hD).2 (hz.2.2.trans_le hD1)⟩⟩
  have hJint:=actual_nested_lift_period_int hJp
  have hAct:∀z∈C,J (B z)+j∈S h:=fun z hz=>add_mem (hJm (hBm hz)) j
  have huc:ContinuousOn u C:=M.diff'.continuousOn.comp ((hJd.continuousOn.comp hBc hBm).add continuousOn_const) hAct
  have hum:MapsTo u C (ball 0 1):=fun z hz=>M.maps' (hAct _ hz)
  have hPhys:∀z∈C,R (u z)=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    change R (M.T' (J (B z)+j))=_
    rw[←hJint _ (hBm hz) j,hJP _ (add_mem (hBm hz) j),A.chart.af.per (hBm hz) j,hBP _ hz]
  have hFull:∀z∈C,R (G (u z))=w z:=by
    intro z hz
    dsimp[u,w];rw[hCal _ hz,hJP _ (hBm (hg hz)),hBP _ (hg hz)]
  let De:ℂ→ℂ:=fun z=>M.T' (M.T z+j)
  have hDeM:MapsTo De (ball 0 1) (ball 0 1):=fun z hz=>M.maps' (add_mem (M.maps hz) j)
  have hDeD:DifferentiableOn ℂ De (ball 0 1):=M.diff'.comp (M.diff.add_const _)
    (fun z hz=>add_mem (M.maps hz) j)
  have h0:(0:ℂ)∈ball 0 1:=by simp
  have hU0:u₀∈ball (0:ℂ) 1:=hDeM h0
  have hA:α∈Icc α β:=left_mem_Icc.2 hαβ.le
  have hUL:Tendsto (fun t:ℝ=>u (α,t)) (𝓝[>]0) (𝓝 u₀):=by
    have H:=((hDeD.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp hRef)
    exact H.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
      (fun t ht=>by
        change De (M.T' (J (B (α,t))))=u (α,t)
        dsimp[De,u];rw[M.right _ (hJm (hBm ⟨hA,ht⟩))]))
  have hT:∀z∈C,M.T (u z)=J (B z)+j:=fun z hz=>M.right _ (hAct _ hz)
  have hPhysT:Tendsto (fun t:ℝ=>A.P (B (θ,t))) (𝓝[>]0) (𝓝 v):=by
    have H:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 v):=by
      simp only[physicalStrip_eq_angle_ray];exact hVL
    exact H.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
      fun t ht=>(hBP _ ⟨hθ,ht⟩).symm)
  have hBmem:∀ᶠ t:ℝ in 𝓝[>]0,B (θ,t)∈S A.h:=
    (show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono fun _ ht=>hBm ⟨hθ,ht⟩
  have hL:=hLow hBmem (fun O hO=>hPhysT.eventually (mem_nhdsSet_iff_forall.1 hO v hv))
  have hJlim:Tendsto (fun t:ℝ=>(J (B (θ,t))).im) (𝓝[>]0) (𝓝 0):=
    tendsto_order.2 ⟨fun x hx=>hBmem.mono fun _ ht=>hx.trans (hJm ht).1,fun _ hx=>hL _ hx⟩
  have hLim:Tendsto (fun t:ℝ=>(M.T (u (θ,t))).im) (𝓝[>]0) (𝓝 0):=
    hJlim.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono fun t ht=>by
      change (J (B (θ,t))).im=(M.T (u (θ,t))).im
      rw[hT _ ⟨hθ,ht⟩];simp[add_im])
  exact ⟨huc,hum,hPhys,hFull,hU0,hUL,hLim,hT⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
