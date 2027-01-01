/- Actual finite-center root-sector approximation by landed internal
directions. No assumed orientation or boundary continuation: both
are kernel-checked for the physical center. -/
module
public import GeneralMultibrot.UnboundedActualPhaseRayOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.UnboundedCenterSectorIncidenceCore GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.UnboundedActualPhaseRayOrder GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedActualCenterSideApprox
set_option maxHeartbeats 2000000

theorem actual_center_angle_landing {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p):
    ∃ F:ℝ→ℂ,Continuous F ∧ range F=frontier (filledJuliaSet d c) ∧
      ∀ θ:ℝ,θ∈landingAngles d hd c (F θ):=by
  obtain ⟨_,J,hJ,hRan,hNear⟩:=center_dynamical_local_connectivity hd hc
  let A:ℝ→sphere (0:ℂ) 1:=fun θ=>⟨phaseAngle θ,mem_sphere_zero_iff_norm.2 (norm_phaseAngle θ)⟩
  have hAc:Continuous A:=(show Continuous (phaseAngle:ℝ→ℂ) by unfold phaseAngle;fun_prop).subtype_mk _
  have hAs:Surjective A:=by
    intro u
    obtain ⟨θ,hθ⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 u.2)
    exact ⟨θ,Subtype.ext hθ⟩
  refine ⟨J∘A,hJ.comp hAc,?_,?_⟩
  · rw [range_comp,hAs.range_eq,image_univ,hRan]
  · intro θ
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 (J (A θ)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hN⟩:=hNear ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hN (A θ) t ht

lemma center_landing_unique {d:ℕ} {hd:2≤d} {c:ℂ} {F:ℝ→ℂ}
    (hF:∀ θ,θ∈landingAngles d hd c (F θ)) {θ:ℝ} {q:ℂ} :
    θ∈landingAngles d hd c q↔F θ=q:=
  ⟨fun h=>tendsto_nhds_unique (hF θ) h,fun h=>h ▸ hF θ⟩

lemma closed_disk_minus_mark_preconnected:IsPreconnected (closedBall (0:ℂ) 1 \ {1}) := by
  refine (StarConvex.isPathConnected (a:=(0:ℂ)) ?_ (show (0:ℂ)∈closedBall 0 1 \ {1} by simp)).isConnected.isPreconnected
  intro x hx s t hs ht hst
  rw [smul_zero,zero_add]
  have hx' := mem_closedBall_zero_iff.1 hx.1
  have ht1:t≤1:=by linarith
  have hn:‖t•x‖=t*‖x‖:=by rw [norm_smul,Real.norm_of_nonneg ht]
  refine ⟨mem_closedBall_zero_iff.2 (by rw [hn];nlinarith [norm_nonneg x]),?_⟩
  intro he
  have h1:t•x=1:=he
  rw [h1,norm_one] at hn
  have h2:t=1:=by nlinarith [norm_nonneg x]
  rw [h2,one_smul] at h1
  exact hx.2 h1

/-- Every point of the physical closed phase minus its common mark
lies inside the same genuine sector as its orbit center. -/
theorem actual_phase_inside_sector {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {U:Set ℂ} {z:ℂ} (B:ClosedPhaseChart U z) (hUK:closure U⊆filledJuliaSet d c)
    {a b:ℝ} (ha:a∈landingAngles d hd c (B.H 1)) (hb:b∈landingAngles d hd c (B.H 1))
    (hZ:z∈connectedComponentIn (actualClosedRay hd c a (B.H 1)∪actualClosedRay hd c b (B.H 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)))
    {w:ℂ} (hw:‖w‖≤1) (hw1:w≠1):
    B.H w∈connectedComponentIn (actualClosedRay hd c a (B.H 1)∪actualClosedRay hd c b (B.H 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)):=by
  let G:=actualClosedRay hd c a (B.H 1)∪actualClosedRay hd c b (B.H 1)
  have hA:Tendsto (fun s=>physicalStrip hd c (s,a)) (𝓝[>]0) (𝓝 (B.H 1)):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using ha
  have hB:Tendsto (fun s=>physicalStrip hd c (s,b)) (𝓝[>]0) (𝓝 (B.H 1)):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hb
  have hLine:=actual_closed_pair_line hd hc hA hB
  let D:=B.H '' (closedBall (0:ℂ) 1 \ {1})
  have hDc:IsPreconnected D:=closed_disk_minus_mark_preconnected.image _ (B.cont.mono sdiff_subset)
  have hDK:D⊆Gᶜ:=by
    rintro _ ⟨v,hv,rfl⟩ hg
    have hK:=hUK (B.bijClosed.mapsTo hv.1)
    have hm:B.H v∈({B.H 1}:Set ℂ):=hLine.2 ▸ (⟨hK,hg⟩:B.H v∈filledJuliaSet d c∩G)
    have he:B.H v=B.H 1:=mem_singleton_iff.1 hm
    exact hv.2 (B.bijClosed.injOn hv.1 (by simp) he)
  have hz:z∈D:=⟨0,by simp,B.base⟩
  have hwD:B.H w∈D:=⟨w,⟨mem_closedBall_zero_iff.2 hw,hw1⟩,rfl⟩
  have he:=hDc.subset_connectedComponentIn hz hDK hwD
  rwa [←connectedComponentIn_eq hZ] at he

/-- The true angular representatives of every nonzero internal
direction can be selected in the genuine marked external sector. -/
theorem actual_phase_sector_pairs {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {U:Set ℂ} {z:ℂ} (B:ClosedPhaseChart U z) (hUK:closure U⊆filledJuliaSet d c)
    (hBoundary:∀w:ℂ,‖w‖=1→B.H w∈frontier (filledJuliaSet d c))
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (ha:a∈landingAngles d hd c (B.H 1)) (hb:b∈landingAngles d hd c (B.H 1))
    (hZ:z∈connectedComponentIn (actualClosedRay hd c a (B.H 1)∪actualClosedRay hd c b (B.H 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2))):
    ∀ φ∈Ioo (0:ℝ) 1,∃ θ∈Ioo a b,θ∈landingAngles d hd c (B.H (phaseAngle φ)):=by
  obtain ⟨F,hF,hRan,hLand⟩:=actual_center_angle_landing hd hc
  intro φ hφ
  have hNe:phaseAngle φ≠1:=by
    intro he
    have he':phaseAngle φ=phaseAngle 0:=by simpa [phaseAngle] using he
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he'
    have hJ0:(0:ℝ)<j:=by linarith [hφ.1]
    have hJ1:(j:ℝ)<1:=by linarith [hφ.2]
    exact (by omega:¬((0:ℤ)<j∧j<1)) ⟨by exact_mod_cast hJ0,by exact_mod_cast hJ1⟩
  have hB:=hBoundary (phaseAngle φ) (norm_phaseAngle φ)
  obtain ⟨θ,hθ⟩:B.H (phaseAngle φ)∈range F:=hRan.symm ▸ hB
  have hL:θ∈landingAngles d hd c (B.H (phaseAngle φ)):=hθ ▸ hLand θ
  have hIn:=actual_phase_inside_sector hd hc.mem_multibrotSet B hUK ha hb hZ (norm_phaseAngle φ).le hNe
  have hA:Tendsto (fun s=>physicalStrip hd c (s,a)) (𝓝[>]0) (𝓝 (B.H 1)):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using ha
  have hB':Tendsto (fun s=>physicalStrip hd c (s,b)) (𝓝[>]0) (𝓝 (B.H 1)):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hb
  exact angle_inside_actual_sector hd hc.mem_multibrotSet hab hb1 hA hB' hIn hL

/-- Every sequence of nonzero internal directions approaching the
root from its positive/angular-zero side has a subsequence whose
actual external phases approach the genuine left endpoint a. The
same argument at 1 gives the right endpoint b. -/
theorem actual_phase_sector_endpoint_limits {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {U:Set ℂ} {z:ℂ} (B:ClosedPhaseChart U z) (hUK:closure U⊆filledJuliaSet d c)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1) (ha:a∈landingAngles d hd c (B.H 1))
    (hNo:∀ θ∈Ioo a b,θ∉landingAngles d hd c (B.H 1))
    (hMid:∃ θ∈Ioo a b,θ∈landingAngles d hd c (B.H (phaseAngle (1/2))))
    {α θ:ℕ→ℝ} (hα:∀n,α n∈Ioo (0:ℝ) 1)
    (hΘ:∀n,θ n∈Ioo a b∧θ n∈landingAngles d hd c (B.H (phaseAngle (α n)))):
    (Tendsto α atTop (𝓝 0)→Tendsto θ atTop (𝓝 a)) ∧
    (Tendsto α atTop (𝓝 1)→Tendsto θ atTop (𝓝 b)):=by
  obtain ⟨F,hF,_,hLand⟩:=actual_center_angle_landing hd hc
  obtain ⟨mid,hmid,hmidL⟩:=hMid
  have hComp:ContinuousOn (fun t:ℝ=>B.H (phaseAngle t)) univ:=B.cont.comp
    (by unfold phaseAngle;fun_prop) (fun t _=>mem_closedBall_zero_iff.2 (norm_phaseAngle t).le)
  have hLim {x:ℝ} (hx:phaseAngle x=1) (hX:Tendsto α atTop (𝓝 x)):
      Tendsto (fun n=>F (θ n)) atTop (𝓝 (B.H 1)):=by
    have hC:Continuous (fun t:ℝ=>B.H (phaseAngle t)):=continuousOn_univ.mp hComp
    have hh:=(hC.tendsto x).comp hX
    change Tendsto (fun n=>B.H (phaseAngle (α n))) atTop (𝓝 (B.H (phaseAngle x))) at hh
    rw [hx] at hh
    exact hh.congr (fun n=>(center_landing_unique hLand).1 (hΘ n).2 |>.symm)
  constructor
  · intro hT
    have hL:=hLim (x:=0) (by simp [phaseAngle]) hT
    apply Metric.tendsto_nhds.2
    intro ε hε
    by_contra! hFail
    obtain ⟨n,hN,hNε⟩:=exists_seq_forall_of_frequently (not_eventually.1 hFail)
    obtain ⟨q,hq,τ,hτ,hSub⟩:=isCompact_Icc.tendsto_subseq (x:=fun j=>θ (n j)) (fun j=>Ioo_subset_Icc_self (hΘ _).1)
    have hComp:=hτ.tendsto_atTop
    have hSeq:=hN.comp hComp
    have hSub':Tendsto (fun j=>θ (n (τ j))) atTop (𝓝 q):=hSub
    have hFQ:F q=B.H 1:=tendsto_nhds_unique ((hF.tendsto q).comp hSub') (hL.comp hSeq)
    have hqEnd:q=a∨q=b:=by
      rcases hq.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      · rcases hq.2.eq_or_lt with h'|h'
        · exact Or.inr h'
        · exact (hNo q ⟨h,h'⟩ ((center_landing_unique hLand).2 hFQ)).elim
    have hEv:∀ᶠ j in atTop,θ (n (τ j))≤mid:=by
      filter_upwards [(hT.comp hSeq).eventually_lt_const (by norm_num: (0:ℝ)<1/2)] with j hj
      exact (actual_phase_ray_order hd hc.mem_multibrotSet B hUK hab hb1 ha (hα _).1 hj (by norm_num)
        (hΘ _).1 hmid (hΘ _).2 hmidL).le
    have hQ:=le_of_tendsto hSub' hEv
    have he:q=a:=hqEnd.resolve_right (by intro h;rw [h] at hQ;linarith [hmid.2])
    have hDist:=ge_of_tendsto ((continuous_id.dist continuous_const).tendsto q |>.comp hSub')
      (Eventually.of_forall (fun j=>not_not.mp (hNε (τ j))))
    exact (not_le_of_gt hε) (by simpa [he] using hDist)
  · intro hT
    have hL:=hLim (x:=1) (by simpa [Int.cast_one,phaseAngle] using phaseAngle_add_int 0 1) hT
    apply Metric.tendsto_nhds.2
    intro ε hε
    by_contra! hFail
    obtain ⟨n,hN,hNε⟩:=exists_seq_forall_of_frequently (not_eventually.1 hFail)
    obtain ⟨q,hq,τ,hτ,hSub⟩:=isCompact_Icc.tendsto_subseq (x:=fun j=>θ (n j)) (fun j=>Ioo_subset_Icc_self (hΘ _).1)
    have hSeq:=hN.comp hτ.tendsto_atTop
    have hSub':Tendsto (fun j=>θ (n (τ j))) atTop (𝓝 q):=hSub
    have hFQ:F q=B.H 1:=tendsto_nhds_unique ((hF.tendsto q).comp hSub') (hL.comp hSeq)
    have hqEnd:q=a∨q=b:=by
      rcases hq.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      · rcases hq.2.eq_or_lt with h'|h'
        · exact Or.inr h'
        · exact (hNo q ⟨h,h'⟩ ((center_landing_unique hLand).2 hFQ)).elim
    have hEv:∀ᶠ j in atTop,mid≤θ (n (τ j)):=by
      filter_upwards [(hT.comp hSeq).eventually_const_lt (by norm_num:(1/2:ℝ)<1)] with j hj
      exact (actual_phase_ray_order hd hc.mem_multibrotSet B hUK hab hb1 ha (by norm_num) hj (hα _).2 hmid
        (hΘ _).1 hmidL (hΘ _).2).le
    have hQ:=ge_of_tendsto hSub' hEv
    have he:q=b:=hqEnd.resolve_left (by intro h;rw [h] at hQ;linarith [hmid.1])
    have hDist:=ge_of_tendsto ((continuous_id.dist continuous_const).tendsto q |>.comp hSub')
      (Eventually.of_forall (fun j=>not_not.mp (hNε (τ j))))
    exact (not_le_of_gt hε) (by simpa [he] using hDist)

end GeneralMultibrot.UnboundedActualCenterSideApprox
