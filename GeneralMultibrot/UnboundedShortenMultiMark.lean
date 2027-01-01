/- The degree-d multi-mark obstruction in cross-phase shortening.
The small chord only selects a nearby fixed internal angle. The genuine
common contact, not a degree-two argument, forces the selected deck
translation to be zero. -/
module
public import GeneralMultibrot.CenterContactClassification
public import GeneralMultibrot.CenterPhaseDynamics
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualBasinBlaschke
public import GeneralMultibrot.AttractingBasinImmediate
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactUniqueness
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1500000

/-- A holomorphic disk map has only one fixed point if its derivative
at a fixed point is strictly contractive. -/
theorem disk_attracting_fixed_unique {F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (ball 0 1))(hFm:MapsTo F (ball 0 1) (ball 0 1))
    {a b:ℂ}(ha:a∈ball (0:ℂ) 1)(hb:b∈ball (0:ℂ) 1)
    (hFa:F a=a)(hFb:F b=b)(hDer:‖deriv F a‖<1):b=a:=by
  have ha1:‖a‖<1:=mem_ball_zero_iff.1 ha
  let M:=m a
  let N:=m (-a)
  let H:=M∘F∘N
  have hMm:MapsTo M (ball 0 1) (ball 0 1):=m_maps ha1
  have hNm:MapsTo N (ball 0 1) (ball 0 1):=m_maps (by simpa using ha1)
  have hMd:DifferentiableOn ℂ M (ball 0 1):=m_holo ha1
  have hNd:DifferentiableOn ℂ N (ball 0 1):=m_holo (by simpa using ha1)
  have hHd:DifferentiableOn ℂ H (ball 0 1):=hMd.comp (hF.comp hNd hNm) (hFm.comp hNm)
  have hHm:MapsTo H (ball 0 1) (ball 0 1):=hMm.comp (hFm.comp hNm)
  have hN0:N 0=a:=by simp [N]
  have hH0:H 0=0:=by dsimp [H,Function.comp_def];rw [hN0,hFa];exact m_self a
  have hN':HasDerivAt N (deriv N 0) 0:=(hNd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hM':HasDerivAt M (deriv M a) a:=(hMd.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hM'N:HasDerivAt M (deriv M a) (N 0):=by rwa [hN0]
  have hInv:(fun z:ℂ=>M (N z))=ᶠ[𝓝 0] id:=by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    simpa [M,N] using m_inv (a:=-a) (by simpa using ha1) hz
  have hProd:deriv M a*deriv N 0=1:=((hM'N.comp 0 hN').congr_of_eventuallyEq hInv.symm).unique (hasDerivAt_id 0)
  have hD:HasDerivAt F (deriv F a) (N 0):=by rw [hN0];exact (hF.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hM'F:HasDerivAt M (deriv M a) ((F∘N) 0):=by simpa [Function.comp_def,hN0,hFa] using hM'
  have hHD:deriv H 0=deriv F a:=by
    rw [(hM'F.comp 0 (hD.comp 0 hN')).deriv]
    rw [show deriv M a*(deriv F a*deriv N 0)=deriv F a*(deriv M a*deriv N 0) by ring,hProd,mul_one]
  have hMb:M b∈ball (0:ℂ) 1:=hMm hb
  have hFix:H (M b)=M b:=by
    have hNM:N (M b)=b:=m_inv ha1 hb
    dsimp [H,Function.comp_def]
    rw [hNM,hFb]
  have hh:=disk_fixed_unique_of_attracting hHd hHm hH0 (hHD.symm ▸ hDer) hMb hFix
  exact m_inj ha1 hb ha (hh.trans (m_self a).symm)

/-- Exact chord-based choice of the nearest fixed-angle residue. -/
theorem phase_chord_near_integer {x ε:ℝ}(hε:0≤ε)
    (h:‖phaseAngle x-1‖≤ε):
    ∃ r:ℤ,|x-r|≤ε/4 := by
  let r:ℤ:=⌊x+1/2⌋
  let y:ℝ:=x-r
  have hr0:(r:ℝ)≤x+1/2:=Int.floor_le _
  have hr1:x+1/2<r+1:=Int.lt_floor_add_one _
  have hy:|y|≤1/2:=by
    rw [abs_le];dsimp [y];constructor <;> linarith
  have hphase:phaseAngle x=phaseAngle y:=phaseAngle_eq_iff.2 ⟨r,by dsimp [y];ring⟩
  rw [hphase] at h
  have hEq:‖phaseAngle y-1‖=2*|Real.sin (π*y)|:=by
    unfold phaseAngle
    rw [mul_comm ((2*π*y:ℝ):ℂ) I,Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2*π*y:ℝ)/2=π*y by ring]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_two]
  have hs:=Real.mul_abs_le_abs_sin (x:=π*y) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hy Real.pi_pos.le).trans_eq (by ring))
  rw [abs_mul,abs_of_pos Real.pi_pos,show 2/π*(π*|y|)=2*|y| by field_simp] at hs
  rw [hEq] at h
  exact ⟨r,by dsimp [y] at *;linarith⟩

/-- Among the d−1 candidates the actual distinguished phase forces
the integer deck adjustment to be zero, even for d>2. -/
theorem distinguished_residue_zero {d:ℕ}(hd:2≤d){φ ε:ℝ}{a:ℤ}
    (hφ:|φ|≤1/2)(hε:ε≤1/2)
    (hNear:|((d-1:ℕ):ℝ)*φ-a|≤ε/4)
    (hMark:phaseAngle ((a:ℝ)/((d-1:ℕ):ℝ))=1):a=0 := by
  have hD:1≤((d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤d-1 by omega)
  have hD0:0<((d-1:ℕ):ℝ):=by linarith
  have h0:phaseAngle (0:ℝ)=1:=by simp [phaseAngle]
  rw [←h0] at hMark
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hMark
  have ha:(a:ℝ)=((d-1:ℕ):ℝ)*m:=by
    simp only [zero_add] at hm
    have hh:=(div_eq_iff hD0.ne').1 hm
    linarith
  by_contra hna
  have hm0:m≠0:=by
    intro he
    apply hna
    rw [he,Int.cast_zero,mul_zero] at ha
    exact_mod_cast ha
  have hm1:(1:ℝ)≤|(m:ℝ)|:=by rw [←Int.cast_abs];exact_mod_cast (Int.one_le_abs hm0)
  have hdist:1/2≤|φ-(m:ℝ)|:=by
    have hh:=abs_sub_abs_le_abs_sub (m:ℝ) φ
    rw [abs_sub_comm] at hh
    linarith
  rw [ha,←mul_sub,abs_mul,abs_of_pos hD0] at hNear
  have hh:=mul_le_mul_of_nonneg_left hdist hD0.le
  nlinarith

/-- Actual distinct phase closures have at most their unique physical
contact. Thus coincidence of any two candidate fixed internal angles
identifies both with the distinguished common contact. -/
theorem common_contact_selects_distinguished {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j)
    (hMarki:G.H i 1∈phaseContacts d c n i)
    (hMarkj:G.H j 1∈phaseContacts d c n j)
    {u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(he:G.H i u=G.H j v):
    u=1∧v=1 := by
  obtain ⟨A,hA⟩:=G.chart i hi.le
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have huB:u∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hu.le
  have hvB:v∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hv.le
  have h1:G.H i u∈closure (phaseFatou d c i):=hA.symm ▸ A.bijClosed.mapsTo huB
  have h2:G.H j v∈closure (phaseFatou d c j):=hB.symm ▸ B.bijClosed.mapsTo hvB
  have hne:phaseFatou d c i≠phaseFatou d c j:=center_actual_phase_distinct hd hc hi hj hij
  have hci:G.H i u∈phaseContacts d c n i:=⟨h1,j,hj,hne.symm,he.symm ▸ h2⟩
  have hcj:G.H j v∈phaseContacts d c n j:=⟨h2,i,hi,hne,he ▸ h1⟩
  have hiEq:=actual_center_phase_contacts_subsingleton hd hc i hci hMarki
  have hjEq:=actual_center_phase_contacts_subsingleton hd hc j hcj hMarkj
  rw [hA] at hiEq
  rw [hB] at hjEq
  have hOne:(1:ℂ)∈closedBall 0 1:=by simp
  exact ⟨A.bijClosed.injOn huB hOne hiEq,B.bijClosed.injOn hvB hOne hjEq⟩

end GeneralMultibrot.UnboundedShorten
