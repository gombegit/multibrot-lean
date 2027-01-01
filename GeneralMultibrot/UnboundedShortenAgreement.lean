/- Actual same- and cross-phase agreement in the puncture complement.
The deck residues are selected by the nonbinary physical marked
return, not by treating the d-ary phase as binary. -/
module
public import GeneralMultibrot.UnboundedShortenStrandState
public import GeneralMultibrot.UnboundedShortenSmallLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedDiskMetric (transfer)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

lemma actual_all_mark_maps {d n:ℕ}{c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (HS:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g):
    ∀w∈(centerMarks_finite hc).toFinset,
      ∃j:ℤ,∃B:ℂ→ℂ,∃δ:ℝ,GMap {z|greenPotential d c z<(d:ℝ)^(-s)} w B δ (g (phaseIndex n j)):=by
  intro w hw
  have hw':w∈centerMarks d c:=(Set.Finite.mem_toFinset _).1 hw
  rw [centerMarks_eq hc] at hw'
  obtain ⟨j,hj,rfl⟩:=hw'
  exact ⟨(j:ℤ),G.H j,δ,by rw [phaseIndex_nat hj];exact HS.maps j hj⟩

/-- Same actual strand: local inverse equality from genuine small
accumulated argument, with every physical puncture represented. -/
theorem actual_agree_same {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (HS:StrongPhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i:ℕ}(S:PhysicalStrand d n c G τ K C₀ i)
    {z z':ℍ}{t t':unitInterval}(hz:dist z (S.path t)<1)(hz':dist z' (S.path t')<1)
    (he:S.Q (S.J τ z)=S.Q (S.J τ z')):S.J τ z=S.J τ z':=by
  have hS:=S.good_piece_same hd hc HS.toPhysicalSetup (m:=τ) (by omega) hz hz'
  have hK:=HS.hK
  have hM:96*ε₁*(2*K+2)≤1:=by
    have hle:2*K+2≤8*K+8*(d:ℝ)*τ+40:=by nlinarith [Nat.cast_nonneg (α:=ℝ) τ,show 0≤(d:ℝ) by positivity]
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0≤96*ε₁ from mul_nonneg (by norm_num) HS.e1.le),HS.angle_budget,HS.e2,HS.e1.le]
  obtain ⟨Γ,hB,hΩ,hArgs⟩:=hS.mono hM
  have hQ:Univ (((centerMarks_finite hc).toFinset:Set ℂ)ᶜ) S.Q:=by simpa using S.cov
  apply closed_of_ang hQ Γ hB he hΩ
  intro w hw
  obtain ⟨j,B,δ,hG⟩:=actual_all_mark_maps hc HS.toPhysicalSetup w hw
  exact ⟨B,δ,g (phaseIndex n j),hG,(hArgs j (mem_univ _)).1,(hArgs j (mem_univ _)).2⟩

/-- Cross-phase actual agreement, first constructing the exact nearby
integer residues by five physical pieces, then closing the six-piece
path after the residue-corrected previous-level decks. The only
family consistency input says based covers chosen at the same
physical vertex are literally the same cover. -/
theorem actual_agree_diff {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (HS:StrongPhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j)
    (S:PhysicalStrand d n c G τ K C₀ i)(U:PhysicalStrand d n c G τ K C₀ j)
    (hFamily:S.Q 0=U.Q 0→S.Q=U.Q)
    {z z':ℍ}{t t':unitInterval}(hz:dist z (S.path t)<1)(hz':dist z' (U.path t')<1)
    (he:S.Q (S.J τ z)=U.Q (U.J τ z')):
    S.Q=U.Q ∧ S.J τ z=U.J τ z':=by
  let H₀:=HS.toPhysicalSetup
  let r:=sh/(d:ℝ)^τ
  let r':=(d:ℝ)*r
  let y:=-Real.log (1-2*ε₁)/(2*π)
  obtain ⟨hr,hrr,hrY,hY1,hSmall,hy,hLogR,hLogR'⟩:=actual_link_height_numbers hd H₀
  have hτ:=H₀.hτ
  have hS0:dist S.a (S.path 0)<1:=by simp
  have hU0:dist U.a (U.path 0)<1:=by simp
  have he':S.Q (S.J (τ-1) z)=U.Q (U.J (τ-1) z'):=by
    rw [←S.J_prev_proj hd hτ,←U.J_prev_proj hd hτ,he]
  have g1:=S.good_piece_same hd hc H₀ (m:=τ) (by omega) (z:=S.a) hS0 hz
  have g2:=U.good_piece_same hd hc H₀ (m:=τ) (by omega) (z':=U.a) hz' hU0
  have g3:=U.good_piece_same hd hc H₀ (m:=τ-1) le_rfl (z:=U.a) hU0 hz'
  have g4:=S.good_piece_same hd hc H₀ (m:=τ-1) le_rfl (z':=S.a) hz hS0
  rw [S.anchor_now hd] at g1
  rw [U.anchor_now hd] at g2
  rw [U.anchor_prev hd hτ] at g3
  rw [S.anchor_prev hd hτ] at g4
  obtain ⟨a,ha⟩:=actual_angle_calibration hd hc HS hi hj hij S.cov U.cov S.Ac S.Am S.Ae U.Ac U.Am U.Ae
    U.small hr hrr hrY hY1 hy hLogR hLogR' he he' g1 g2 g3 g4
  obtain ⟨b,hb⟩:=actual_angle_calibration hd hc HS hj hi hij.symm U.cov S.cov U.Ac U.Am U.Ae S.Ac S.Am S.Ae
    S.small hr hrr hrY hY1 hy hLogR hLogR' he.symm he'.symm g2.symm g1.symm g4.symm g3.symm
  obtain ⟨F,V,hFd,hFm,hVd,hVm,hVe,hFe,hFV,hVA,hFix⟩:=
    actual_modified_deck_return hd hc G hi S.cov S.Ac S.Am S.Ae S.Rd S.Rm S.Re S.RA a
  obtain ⟨R,W,hRd,hRm,hWd,hWm,hWe,hRe,hRW,hWB,hFix'⟩:=
    actual_modified_deck_return hd hc G hj U.cov U.Ac U.Am U.Ae U.Rd U.Rm U.Re U.RA b
  obtain ⟨T,hTd,hTm,hTe,hT0,_⟩:=transfer U.cov S.cov (mem_ball_zero_iff.1 (U.J_mem τ z'))
    (mem_ball_zero_iff.1 (S.J_mem τ z)) he
  have hTe':∀u∈ball (0:ℂ) 1,S.Q (T u)=U.Q u:=fun u hu=>hTe _ (mem_ball_zero_iff.1 hu)
  let x:=V (S.J (τ-1) z)
  let x':=W (U.J (τ-1) z')
  have hx:x∈ball (0:ℂ) 1:=hVm (S.J_mem _ _)
  have hx':x'∈ball (0:ℂ) 1:=hWm (U.J_mem _ _)
  have hEnd:S.Q x=S.Q (T x'):=by
    dsimp [x,x']
    rw [hVe _ (S.J_mem _ _),hTe' _ hx',hWe _ (U.J_mem _ _),he']
  have hr':0<r':=hr.trans_le hrr
  have hNearA:|S.φ-((d:ℝ)*S.φ-a)|≤ε₂/4:=by
    rw [show S.φ-((d:ℝ)*S.φ-a)=-(((d-1:ℕ):ℝ)*S.φ-a) by
      rw [Nat.cast_sub (by omega:1≤d),Nat.cast_one];ring,abs_neg]
    exact ha
  have hNearB:|U.φ-((d:ℝ)*U.φ-b)|≤ε₂/4:=by
    rw [show U.φ-((d:ℝ)*U.φ-b)=-(((d-1:ℕ):ℝ)*U.φ-b) by
      rw [Nat.cast_sub (by omega:1≤d),Nat.cast_one];ring,abs_neg]
    exact hb
  have t1:=S.good_piece_transferred hd hc H₀ hVd hVm hVe (m:=τ-1) le_rfl (z':=S.a) hz hS0
  rw [S.anchor_prev hd hτ,arm_deck_shift hVA hr'] at t1
  have t2:=
    actual_small_link hd hc H₀ hi hr hrr hSmall hNearA hLogR hLogR'
      (physicalArm_cont S.Ac) (physicalArm_mem S.Am) (physicalArm_proj G S.Ae)
  have t3:=g1
  have t4:=U.good_piece_transferred hd hc H₀ hTd hTm hTe' (m:=τ) (by omega) (z':=U.a) hz' hU0
  rw [hT0,U.anchor_now hd] at t4
  have hTB:Continuous (T∘physicalArm U.A):=hTd.continuousOn.comp_continuous (physicalArm_cont U.Ac)
    (fun u=>mem_ball_zero_iff.2 (physicalArm_mem U.Am u))
  have hTBm:∀u,‖T (physicalArm U.A u)‖<1:=
    fun u=>mem_ball_zero_iff.1 (hTm (mem_ball_zero_iff.2 (physicalArm_mem U.Am u)))
  have hTBe:∀u,S.Q (T (physicalArm U.A u))=G.H j (ee u):=by
    intro u
    rw [hTe' _ (mem_ball_zero_iff.2 (physicalArm_mem U.Am u)),physicalArm_proj G U.Ae]
  have t5:=actual_small_link hd hc H₀ hj hr hrr hSmall hNearB hLogR hLogR' hTB hTBm hTBe
  have hTWd:DifferentiableOn ℂ (T∘W) (ball 0 1):=hTd.comp hWd hWm
  have hTWm:MapsTo (T∘W) (ball 0 1) (ball 0 1):=hTm.comp hWm
  have hTWe:∀u∈ball (0:ℂ) 1,S.Q ((T∘W) u)=U.Q u:=by
    intro u hu
    change S.Q (T (W u))=U.Q u
    rw [hTe' _ (hWm hu),hWe _ hu]
  have t6:=U.good_piece_transferred hd hc H₀ hTWd hTWm hTWe (m:=τ-1) le_rfl (z:=U.a) hU0 hz'
  simp only [Function.comp_apply] at t6
  rw [U.anchor_prev hd hτ,arm_deck_shift hWB hr'] at t6
  have hM:0≤96*ε₁*(2*K+2):=by
    have hK:=H₀.hK
    exact mul_nonneg (mul_nonneg (by norm_num) H₀.e1.le) (by linarith)
  have hN:0≤96*ε₂*(2*(d:ℝ)*τ+7):=mul_nonneg (mul_nonneg (by norm_num) (H₀.e1.le.trans H₀.e12)) (by positivity)
  have hSum:4*(96*ε₁*(2*K+2))+2*(96*ε₂*(2*(d:ℝ)*τ+7))≤1:=by
    have hle:8*K+8≤8*K+8*(d:ℝ)*τ+40:=by nlinarith [show 0≤(d:ℝ)*τ by positivity]
    have h1:=mul_le_mul_of_nonneg_left hle (show 0≤96*ε₁ from mul_nonneg (by norm_num) H₀.e1.le)
    nlinarith [HS.angle_budget,HS.loop_budget,H₀.e2,H₀.e1.le]
  have hQ:Univ (((centerMarks_finite hc).toFinset:Set ℂ)ᶜ) S.Q:=by simpa using S.cov
  have hClosed:x=T x':=
    six_piece_lift_agreement hQ (actual_all_mark_maps hc H₀) hM hN hSum
      t1 t2.symm t3 t4 t5 t6 hEnd
  have hFcur:F x=S.J τ z:=by
    dsimp [x];rw [hFV _ (S.J_mem _ _),←S.J_succ,show τ-1+1=τ by omega]
  have hRcur:R x'=U.J τ z':=by
    dsimp [x'];rw [hRW _ (U.J_mem _ _),←U.J_succ,show τ-1+1=τ by omega]
  have hAt:F (T x')=T (R x'):=by rw [←hClosed,hFcur,hRcur,hT0]
  have hConj:=actual_return_conjugacy_from_one_point hd S.cov U.cov hFd hFm hRd hRm hTd hTm hFe hRe hTe' hx' hAt
  obtain ⟨_,_,hZero⟩:=actual_cross_phase_mark_selector hd hc G hi hj hij S.mark U.mark
    S.small U.small (by linarith [H₀.e2]) ha hb S.Am U.Am S.Ae U.Ae
    hFd hFm hFix.1 hFix.2 hFix'.1 hTm hTe' hConj
  rw [S.A0,U.A0] at hZero
  have hQP:S.Q=U.Q:=hFamily (by
    have h0:=hTe' 0 (mem_ball_zero_iff.2 (by simp))
    rwa [hZero] at h0)
  have hTid:∀u∈ball (0:ℂ) 1,T u=u:=
    lift_eq (convex_ball (0:ℂ) 1).isPreconnected hTd.continuousOn continuousOn_id
      (fun u hu=>S.cov.inj_near (mem_ball_zero_iff.1 (hTm hu)))
      (fun u hu=>by change S.Q (T u)=S.Q u;rw [hTe' _ hu,hQP])
      (mem_ball_zero_iff.2 (by simp)) hZero
  exact ⟨hQP,hT0.symm.trans (hTid _ (U.J_mem _ _))⟩

end GeneralMultibrot.UnboundedShorten
