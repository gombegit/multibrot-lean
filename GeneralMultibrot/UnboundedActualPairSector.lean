/- Exact physical sector membership of a lifted center pair with a
nonzero internal angle. No assumption of a schematic fan: the
neighbor arms are genuine phase charts over the same punctured-plane
cover and the contact is the unique actual intersection mark. -/
module
public import GeneralMultibrot.UnboundedActualCenterCuspFamily
public import GeneralMultibrot.UnboundedLiftSectorTopology
public import GeneralMultibrot.ActualMovingDepthFamily
public import GeneralMultibrot.CenterContactUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedActualCenterNetLift (H)
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedLiftSectorTopology GeneralMultibrot.ArcOrder
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactUniqueness
namespace GeneralMultibrot.UnboundedActualPairSector
set_option maxHeartbeats 3000000

lemma joined_lim {S:Set ℂ} {h:ℝ→ℂ} {v:ℂ} (hc:ContinuousOn h (Ioi 0))
    (hl:Tendsto h (𝓝[>]0) (𝓝 v)) (hv:v∈S) {s₀:ℝ} (hs:0<s₀)
    (hS:∀s,0<s→s≤s₀→h s∈S):JoinedIn S v (h s₀):=by
  refine JoinedIn.ofLine (f:=Function.update (fun x=>h (s₀*x)) 0 v) ?_ (by simp) (by simp) ?_
  · rw [continuousOn_update_iff]
    have e:unitInterval\{0}⊆Ioi (0:ℝ):=fun x hx=>lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    refine ⟨hc.comp (by fun_prop) fun x hx=>mul_pos hs (e hx),fun _=>hl.comp ?_⟩
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hh:Tendsto (fun x:ℝ=>s₀*x) (𝓝 0) (𝓝 (s₀*0)):= (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hs (e hx)
  · rintro _ ⟨x,hx,rfl⟩
    rcases hx.1.eq_or_lt with rfl|h1
    · simpa using hv
    · rw [Function.update_of_ne h1.ne'];exact hS _ (mul_pos hs h1) (by simpa using mul_le_mul_of_nonneg_left hx.2 hs.le)

/-- Genuine radial lift of an internal marked arm. -/
def arm (T:CuspTuple) (s:ℝ):ℂ:=T.A ((2*π*Real.exp s:ℝ):ℂ)

lemma arm_H (s:ℝ):((2*π*Real.exp s:ℝ):ℂ)∈H:=by
  change 0≤((2*π*Real.exp s:ℝ):ℂ).re
  rw [ofReal_re];positivity
lemma arm_Physical {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {j:ℕ} {Q:ℂ→ℂ} {T:CuspTuple}
    (hT:GoodCusp d n c G j Q T) (s:ℝ):Q (arm T s)=G.H j (exp (-((2*π*Real.exp s:ℝ):ℂ))):=hT.A_eq _ (arm_H s)
lemma arm_cont {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {j:ℕ} {Q:ℂ→ℂ} {T:CuspTuple}
    (hT:GoodCusp d n c G j Q T):Continuous (arm T):=by
  apply continuousOn_univ.1
  exact hT.A_cont.comp (by fun_prop) (fun s _=>arm_H s)
lemma arm_bot {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {j:ℕ} {Q:ℂ→ℂ} {T:CuspTuple}
    (hT:GoodCusp d n c G j Q T):Tendsto (arm T) atBot (𝓝 0):=by
  have hT0:Tendsto (fun s:ℝ=>((2*π*Real.exp s:ℝ):ℂ)) atBot (𝓝[H] (0:ℂ)):=by
    have hE:Tendsto (fun s:ℝ=>2*π*Real.exp s) atBot (𝓝 (2*π*0)):=Real.tendsto_exp_atBot.const_mul _
    rw [mul_zero] at hE
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa only [Function.comp_def,ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hE,Eventually.of_forall arm_H⟩
  have hh:ContinuousWithinAt T.A H 0:=hT.A_cont _ (by simp [H])
  exact hT.A_zero ▸ hh.tendsto.comp hT0
lemma arm_top {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {j:ℕ} {Q:ℂ→ℂ} {T:CuspTuple}
    (hT:GoodCusp d n c G j Q T):Tendsto (arm T) atTop (𝓝 T.η):=by
  exact ((actual_cusp_arm_end_limit hT.y_pos hT.τ_im).comp Real.tendsto_exp_atTop).congr
    (fun s=>(hT.A_real _ (Real.exp_pos s)).symm)

/-- The lifted actual pair stays in one of the two adjacent sectors;
all physical separation conditions follow from the actual disjoint
interiors and the unique actual common contact. -/
theorem actual_pair_radial_exit {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j a b:ℕ} (hj:j<n) (ha:a<n) (hb:b<n) (hja:j≠a) (hjb:j≠b)
    {Q:ℂ→ℂ} {T Tₐ Tᵦ:CuspTuple}
    (hT:GoodCusp d n c G j Q T) (hTa:GoodCusp d n c G a Q Tₐ) (hTb:GoodCusp d n c G b Q Tᵦ)
    (hContact:G.H j 1∈phaseContacts d c n j)
    {x t y:ℝ} (hx:x<t) (hy:t<y)
    (hηa:Tₐ.η=exp (x*I)) (hη:T.η=exp (t*I)) (hηb:Tᵦ.η=exp (y*I))
    {w:ℂ} (hw:w.re=0) (hw1:exp (-w)≠1)
    {θ:ℝ} {L:ℝ→ℂ} (hLc:Continuous L) (hL0:Tendsto L atTop (𝓝 (T.A w)))
    (hLe:∀s,L s∈ball (0:ℂ) 1∧Q (L s)=dynamicalDepthPoint d hd c θ s):
    ∀s:ℝ,∃ r:ℝ,1≤r∧((∃v:ℝ,0<v∧(r:ℂ)*L s=pt Tₐ.η Tₐ.y Tₐ.τ v)∨
      (∃v:ℝ,0<v∧(r:ℂ)*L s=pt Tᵦ.η Tᵦ.y Tᵦ.τ v)∨
      ∃ v:ℝ,x≤v∧v≤y∧(r:ℂ)*L s=exp (v*I)):=by
  obtain ⟨C,hC⟩:=G.chart j hj.le
  obtain ⟨Cₐ,hCa⟩:=G.chart a ha.le
  obtain ⟨Cᵦ,hCb⟩:=G.chart b hb.le
  let q:=G.H j 1
  have hQ0:Q 0=q:=by have hh:=hT.A_eq 0 (by simp [H]);simpa [hT.A_zero,q] using hh
  have hqK:q∈filledJuliaSet d c:=closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c) hContact.1
  have hArmI:∀ i<n,∀(S:CuspTuple),GoodCusp d n c G i Q S→∀s,Q (arm S s)∈phaseFatou d c i:=by
    intro i hi S hS s
    obtain ⟨C',hC'⟩:=G.chart i hi.le
    rw [arm_Physical hS,hC']
    apply C'.bijInner.mapsTo
    rw [mem_ball_zero_iff,norm_exp,neg_re,ofReal_re,Real.exp_lt_one_iff]
    have hh:0<2*π*Real.exp s:=by positivity
    linarith
  have hInternal:∀ z∈H,exp (-z)≠1→Q (T.A z)≠q∧Q (T.A z)∈closure (phaseFatou d c j):=by
    intro z hz hne
    have hE:exp (-z)∈closedBall (0:ℂ) 1:=by
      rw [mem_closedBall_zero_iff,norm_exp,neg_re,Real.exp_le_one_iff]
      exact neg_nonpos.2 hz
    rw [hT.A_eq z hz]
    refine ⟨fun h=>hne (C.bijClosed.injOn hE (by simp) ?_),?_⟩
    · change G.H j (exp (-z))=G.H j 1 at h
      rwa [hC] at h
    · rw [hC];exact C.bijClosed.mapsTo hE
  let S:={u:ℂ|‖u‖<1∧u≠0∧(∀v,u≠arm Tₐ v)∧∀v,u≠arm Tᵦ v}
  have hFree:∀ z∈H,exp (-z)≠1→T.A z∈S:=by
    intro z hz hne
    obtain ⟨h0,hcl⟩:=hInternal z hz hne
    refine ⟨hT.A_maps _ hz,fun he=>h0 (by rw [he,hQ0]),?_,?_⟩
    · intro v he
      apply h0
      apply actual_center_phase_contacts_subsingleton hd hc j ?_ hContact
      exact ⟨hcl,a,ha,(center_actual_phase_distinct hd hc hj ha hja).symm,subset_closure (he.symm ▸ hArmI a ha Tₐ hTa v)⟩
    · intro v he
      apply h0
      apply actual_center_phase_contacts_subsingleton hd hc j ?_ hContact
      exact ⟨hcl,b,hb,(center_actual_phase_distinct hd hc hj hb hjb).symm,subset_closure (he.symm ▸ hArmI b hb Tᵦ hTb v)⟩
  have hRay:∀s,L s∈S:=by
    intro s
    have hOutside:Q (L s)∉filledJuliaSet d c:=by
      intro hK
      have hG:=greenPotential_zero_of_mem_filled hd hK
      have hHeight:greenPotential d c 0<(d:ℝ)^(-s):=by rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity
      rw [(hLe s).2,depthPoint_green hd hHeight] at hG
      have hh:0<(d:ℝ)^(-s):=by positivity
      linarith
    refine ⟨mem_ball_zero_iff.1 (hLe s).1,fun he=>hOutside (by rw [he,hQ0];exact hqK),?_,?_⟩
    · intro v he
      apply hOutside
      rw [he]
      exact interior_subset ((connectedComponentIn_subset _ _) (hArmI a ha Tₐ hTa v))
    · intro v he
      apply hOutside
      rw [he]
      exact interior_subset ((connectedComponentIn_subset _ _) (hArmI b hb Tᵦ hTb v))
  let f:ℝ→ℂ:=fun u=>(1-u:ℝ)*(2*π:ℝ)+(u:ℂ)*w
  have hfH:∀u∈unitInterval,f u∈H:=by
    intro u hu
    change 0≤(f u).re
    dsimp [f];simp [add_re,mul_re,mul_im,ofReal_re,ofReal_im,hw]
    have :=hu.2
    nlinarith [show 0≤1-u by linarith,Real.pi_pos]
  have hfN:∀u∈unitInterval,exp (-f u)≠1:=by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl|hu'
    · simpa [f] using hw1
    · intro he
      have hn:=congrArg norm he
      rw [norm_exp,norm_one,Real.exp_eq_one_iff,neg_re] at hn
      dsimp [f] at hn
      simp [add_re,mul_re,mul_im,ofReal_re,ofReal_im,hw] at hn
      have hp:0<(1-u)*(2*π):=by positivity
      linarith
  have hJ₁:JoinedIn S (arm T 0) (T.A w):=by
    refine JoinedIn.ofLine (f:=fun u=>T.A (f u)) (hT.A_cont.comp (by dsimp [f];fun_prop) hfH) ?_ ?_ ?_
    · simp [arm,f]
    · simp [f]
    · rintro _ ⟨u,hu,rfl⟩;exact hFree _ (hfH u hu) (hfN u hu)
  have hwH:w∈H:=hw.ge
  have hJ₂:∀s,JoinedIn S (T.A w) (L s):=by
    intro s
    have hlim:Tendsto (fun u:ℝ=>L (s+u⁻¹-1)) (𝓝[>]0) (𝓝 (T.A w)):=by
      refine hL0.comp ?_
      have hh:=tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_left _ s tendsto_inv_nhdsGT_zero)
      exact hh.congr fun u=>by ring
    have hc':ContinuousOn (fun u:ℝ=>L (s+u⁻¹-1)) (Ioi 0):=by
      refine hLc.comp_continuousOn ?_
      have hne:∀u∈Ioi (0:ℝ),u≠0:=fun u hu=>ne_of_gt hu
      fun_prop (disch:=assumption)
    simpa using joined_lim hc' hlim (hFree _ hwH hw1) one_pos (fun u _ _=>hRay _)
  have hNorm₀:∀s,‖arm T s‖<1:=fun s=>hT.A_maps _ (arm_H s)
  have hNormₐ:∀s,‖arm Tₐ s‖<1:=fun s=>hTa.A_maps _ (arm_H s)
  have hNormᵦ:∀s,‖arm Tᵦ s‖<1:=fun s=>hTb.A_maps _ (arm_H s)
  have hFreeArm:∀s,arm T s∈S:=by
    intro s
    apply hFree _ (arm_H s)
    intro he
    have hn:=congrArg norm he
    rw [norm_exp,norm_one,Real.exp_eq_one_iff,neg_re,ofReal_re] at hn
    have hp:0<2*π*Real.exp s:=by positivity
    linarith
  have hArmNonzero {i:ℕ} {T':CuspTuple} (hT':GoodCusp d n c G i Q T') (hi:i<n):∀s,arm T' s≠0:=by
    intro s he
    obtain ⟨C',hC'⟩:=G.chart i hi.le
    have hEq:=arm_Physical hT' s
    have hQ:Q 0=G.H i 1:=by have hh:=hT'.A_eq 0 (by simp [H]);simpa [hT'.A_zero] using hh
    rw [he,hQ,hC'] at hEq
    have hm:exp (-((2*π*Real.exp s:ℝ):ℂ))∈closedBall (0:ℂ) 1:=by
      rw [mem_closedBall_zero_iff,norm_exp,neg_re,ofReal_re,Real.exp_le_one_iff]
      exact neg_nonpos.2 (by positivity)
    have hh:=C'.bijClosed.injOn (by simp) hm hEq
    have hn:=congrArg norm hh
    rw [norm_exp,neg_re,ofReal_re,norm_one,eq_comm,Real.exp_eq_one_iff] at hn
    have hp:0<2*π*Real.exp s:=by positivity
    linarith
  obtain ⟨α,hα,_,hαT⟩:=log_to_angle (arm_cont hTa) (hArmNonzero hTa ha) hNormₐ (arm_bot hTa) x (hηa ▸ arm_top hTa)
  obtain ⟨κ,hκ,_,hκT⟩:=log_to_angle (arm_cont hT) (hArmNonzero hT hj) hNorm₀ (arm_bot hT) t (hη ▸ arm_top hT)
  obtain ⟨β,hβ,_,hβT⟩:=log_to_angle (arm_cont hTb) (hArmNonzero hTb hb) hNormᵦ (arm_bot hTb) y (hηb ▸ arm_top hTb)
  intro s
  obtain ⟨r,hr,hR⟩:=adjacent_arm_radial_exit hα hκ hβ hNormₐ hNorm₀ hNormᵦ hαT hκT hβT hx hy
    (fun u v=>(hFreeArm v).2.2.1 u |>.symm) (fun u v=>(hFreeArm u).2.2.2 v) (hJ₁.trans (hJ₂ s))
  refine ⟨r,hr,?_⟩
  rcases hR with ⟨u,hu⟩|⟨u,hu⟩|hu
  · exact Or.inl ⟨Real.exp u,Real.exp_pos _,hu.trans (hTa.A_real _ (Real.exp_pos u))⟩
  · exact Or.inr (Or.inl ⟨Real.exp u,Real.exp_pos _,hu.trans (hTb.A_real _ (Real.exp_pos u))⟩)
  · exact Or.inr (Or.inr hu)

end GeneralMultibrot.UnboundedActualPairSector
