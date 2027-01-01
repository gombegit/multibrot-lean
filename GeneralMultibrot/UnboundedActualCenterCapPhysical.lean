/- Actual geometric ingredients of the center PLY loop: the hybrid
model of an exact center is literally the unit disk, so its true
critical-value little fill lies in the actual phase closure. Actual
capped component contains that closure. The excluded center disks
are chosen from true physical spacing, not presumed contained. -/
module
public import GeneralMultibrot.ActualPhaseARelativeAttachment
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.UnboundedActualCapLocalization
public import GeneralMultibrot.UnboundedFrameAllPhaseSpacing
public import GeneralMultibrot.UnboundedPLYActualValuePhase
public import GeneralMultibrot.UnboundedCenterIntegerIndex
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedFrameAllPhaseSpacing GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedJordanIndex (cont_inv)
open GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.UnboundedActualCenterCapPhysical
set_option maxHeartbeats 3000000

lemma zero_iter_power {d:ℕ} (n:ℕ) (z:ℂ):
    (criticalIter d 0)^[n] z=z^(d^n):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [iterate_succ_apply',ih,criticalIter,add_zero,←pow_mul,←pow_succ]

/-- Literal filled Julia set for z^d, all d≥2. -/
lemma filled_zero_disk {d:ℕ} (hd:2≤d):
    filledJuliaSet d 0=closedBall (0:ℂ) 1:=by
  ext z
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hz
    change Bornology.IsBounded (range (fun n:ℕ=>(criticalIter d 0)^[n] z)) at hz
    obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.1 hz
    by_contra! h
    obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt B h
    have hN:∀ m:ℕ,m≤d^m:=by
      intro m;induction m with
      | zero=>simp
      | succ m ih=>
        rw [pow_succ]
        have hh:1≤d^m:=Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
        nlinarith
    have hh:=hB _ (show (criticalIter d 0)^[m] z∈range (fun n:ℕ=>(criticalIter d 0)^[n] z) from ⟨m,rfl⟩)
    rw [zero_iter_power,norm_pow] at hh
    exact (not_lt_of_ge hh) (hm.trans_le (pow_le_pow_right₀ h.le (hN m)))
  · intro hz
    change Bornology.IsBounded (range (fun n:ℕ=>(criticalIter d 0)^[n] z))
    refine isBounded_iff_forall_norm_le.2 ⟨1,?_⟩
    rintro _ ⟨m,rfl⟩
    change ‖(criticalIter d 0)^[m] z‖≤1
    rw [zero_iter_power,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz

/-- In the real period-p center's little-return model the straightened
parameter is 0. The true little fill is inside the closure of its
actual immediate critical basin; this is a compact inverse argument,
not an assumption of parameter or Julia local connectivity. -/
theorem actual_center_little_fill_in_basin_closure {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:IsCenter d c p) (L:LittleReturn d c p) (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V₀:Set ℂ} (T:HybridGeom (a:=a) L J V₀):
    a=0∧littleFill L⊆closure (fatouComponent d c 0):=by
  let K:=littleFill L
  have hK:K⊆L.V:=littleFill_subset_U L |>.trans (subset_closure.trans L.closureIn)
  have hFix:((criticalIter d c)^[p]) 0=0:=hc.periodic.2
  have hEq:=T.conj 0 (T.Ksub h0)
  rw [hFix,T.zero,criticalIter,zero_pow (by omega),zero_add] at hEq
  have ha:a=0:=hEq.symm
  have hImage:J '' K=closedBall (0:ℂ) 1:=by rw [T.image,ha,filled_zero_disk hd]
  have hJ:BijOn J K (closedBall (0:ℂ) 1):=
    ⟨fun z hz=>hImage ▸ mem_image_of_mem J hz,T.inj.mono hK,fun z hz=>hImage.symm ▸ hz⟩
  let B:ℂ→ℂ:=invFunOn J K
  have hBi:=hJ.invOn_invFunOn
  have hBmaps:MapsTo B (closedBall (0:ℂ) 1) K:=hJ.symm hBi.symm |>.mapsTo
  have hB0:B 0=0:=(congrArg B T.zero).symm.trans (hBi.1 h0)
  have hBcont:ContinuousOn B (closedBall (0:ℂ) 1):=hImage ▸ cont_inv (littleFill_isCompact L) (T.cont.mono hK) hJ.injOn
  let O:=B '' ball (0:ℂ) 1
  have hO:O=L.V∩J⁻¹' ball (0:ℂ) 1:=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      have hh:=ball_subset_closedBall hv
      exact ⟨hK (hBmaps hh),by rw [mem_preimage,hBi.2 hh];exact hv⟩
    · rintro ⟨hz,hz'⟩
      have hh:J z∈closedBall (0:ℂ) 1:=ball_subset_closedBall hz'
      have he:J (B (J z))=J z:=hBi.2 hh
      exact ⟨J z,hz',T.inj (hK (hBmaps hh)) hz he⟩
  have hOo:IsOpen O:=hO.symm ▸ T.cont.isOpen_inter_preimage L.Vopen isOpen_ball
  have hOc:IsPreconnected O:=(convex_ball (0:ℂ) 1).isPreconnected.image _ (hBcont.mono ball_subset_closedBall)
  have h0O:(0:ℂ)∈O:=⟨0,mem_ball_self one_pos,hB0⟩
  have hOK:O⊆K:=by rintro _ ⟨z,hz,rfl⟩;exact hBmaps (ball_subset_closedBall hz)
  have hKfill:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hc.periodic.1 L (mem_littleCycle.2 ⟨0,hc.periodic.1,z,hz,rfl⟩)
  have hOint:O⊆interior (filledJuliaSet d c):=interior_maximal (hOK.trans hKfill) hOo
  have hOW:O⊆fatouComponent d c 0:=hOc.subset_connectedComponentIn h0O hOint
  have hKImg:K=B '' closedBall (0:ℂ) 1:=by
    ext z
    constructor
    · intro hz;exact ⟨J z,hJ.mapsTo hz,hBi.1 hz⟩
    · rintro ⟨x,hx,rfl⟩;exact hBmaps hx
  have hcl:K=closure O:=by
    rw [hKImg,show O=B '' ball (0:ℂ) 1 from rfl]
    rw [←closure_ball (0:ℂ) one_ne_zero]
    exact TauCeti.image_closure_eq_closure_image isBounded_ball
      (by rwa [closure_ball _ one_ne_zero]) (fun _ _=>rfl)
  refine ⟨ha,?_⟩
  change K⊆closure (fatouComponent d c 0)
  rw [hcl]
  exact closure_mono hOW

/-- At the physical center the genuine cap at any return depth already
contains the entire chosen open phase, and is bounded and connected.
The actual period-p little filled critical-value phase lies in its
closure whenever it is the actual marked straightening return. -/
theorem actual_center_cap_contains_value_fill {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:IsCenter d c p) (hp:1<p) (G:MarkedPhaseFamily d p c)
    (L:LittleReturn d c p) (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V₀:Set ℂ} (T:HybridGeom (a:=a) L J V₀)
    {V:Set ℂ} (hVo:IsOpen V) (hVb:Bornology.IsBounded V)
    (hB:G.H 1 '' ball 0 1⊆V) (l:ℕ):
    let U:=connectedComponentIn (((criticalIter d c)^[l*p])⁻¹' V) (orbitPoint d c 0 1)
    IsOpen U∧Bornology.IsBounded U∧IsConnected U∧criticalIter d c '' littleFill L⊆closure U:=by
  dsimp only
  let U:=connectedComponentIn (((criticalIter d c)^[l*p])⁻¹' V) (orbitPoint d c 0 1)
  obtain ⟨D,hD⟩:=G.chart 1 hp.le
  have hW:G.H 1 '' ball 0 1=fatouComponent d c (orbitPoint d c 0 1):=hD.symm ▸ D.bijInner.image_eq
  have h0B:orbitPoint d c 0 1∈G.H 1 '' ball 0 1:=⟨0,mem_ball_self one_pos,by rw [hD,D.base];rfl⟩
  have hSub:G.H 1 '' ball 0 1⊆((criticalIter d c)^[l*p])⁻¹' V:=by
    rintro _ ⟨b,hb,rfl⟩
    rw [mem_preimage,actual_phase_power_return hd hc G hp l (mem_ball1.1 hb).le]
    apply hB
    refine ⟨b^(d^l),mem_ball1.2 ?_,rfl⟩
    rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball1.1 hb) (by positivity)
  have hWB:IsPreconnected (G.H 1 '' ball 0 1):=hW.symm ▸ isPreconnected_connectedComponentIn
  have hWU:G.H 1 '' ball 0 1⊆U:=hWB.subset_connectedComponentIn h0B hSub
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c (l*p))).connectedComponentIn
  have hUb:Bornology.IsBounded U:=(iterate_preimage_bounded hd c (l*p) hVb).subset (connectedComponentIn_subset _ _)
  have hUC:IsConnected U:=⟨⟨_,hWU h0B⟩,isPreconnected_connectedComponentIn⟩
  have hK:littleFill L⊆closure (fatouComponent d c 0):=(actual_center_little_fill_in_basin_closure hd hc L h0 T).2
  have h0I:(0:ℂ)∈interior (filledJuliaSet d c):=center_orbit_interior hd hc.periodic.1 hc.periodic.2 0
  refine ⟨hUo,hUb,hUC,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hF:Continuous (criticalIter d c):=by unfold criticalIter;fun_prop
  have hCl:criticalIter d c z∈closure (criticalIter d c '' fatouComponent d c 0):=
    image_closure_subset_closure_image hF ⟨z,hK hz,rfl⟩
  rw [image_fatouComponent hd h0I,show criticalIter d c 0=orbitPoint d c 0 1 by rfl,←hW] at hCl
  exact closure_mono hWU hCl

variable [Deg:CuspDegree]

/-- True physical closed spacing disks around every other phase mark,
contained in its half-radius internal dish. The finite critical-value
puncture set of the period-n return is covered by these exact disks. -/
theorem actual_center_excluded_disks {C:ℝ} (hC:1≤C):
    ∃ A:ℝ,1≤A∧∀ (F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      ∃ Δ:{j:Fin F.n // j.val≠1}→Set ℂ,
        (∀j,IsPreconnected (Δ j))∧(∀j,IsClosed (Δ j))∧
        (∀j,orbitPoint Deg.d c 0 j.1.1∈Δ j)∧
        (∀j,Δ j⊆G.H j.1.1 '' ball 0 (1/2))∧
        otherCriticalValues Deg.d c F.n⊆⋃j,Δ j:=by
  obtain ⟨A,hA,hBound⟩:=actual_frame_all_phase_spacing (Deg:=Deg) hC
  refine ⟨A,hA,?_⟩
  intro F c hc G hS hW hF
  let Δ:({j:Fin F.n // j.val≠1})→Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.1.1)
    (spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.1.1)/(16*A))
  have hN:1<F.n:=by have :=F.two_le;have :=F.nm_pos;change 1<F.k*F.nm; nlinarith
  have hCent:∀ j,orbitPoint Deg.d c 0 j.1.1∈Δ j:=by
    intro j
    have hp:0<spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.1.1):=spacing_pos F.S.finite_toSet F.n_ntriv _
    exact mem_closedBall_self (div_nonneg hp.le (by positivity))
  refine ⟨Δ,fun j=>(convex_closedBall _ _).isPreconnected,fun j=>isClosed_closedBall,hCent,?_,?_⟩
  · intro j
    let i:ℤ:=j.1.1
    have hi:idx F.n i=j.1.1:=by
      dsimp [i,idx];rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.1.2)];simp
    have he:F.w i=orbitPoint Deg.d c 0 j.1.1:=by rw [hW,hi]
    have hE:F.F i=G.H j.1.1:=by rw [hF,hi]
    have hp:0<spacing (F.S:Set ℂ) (F.w i):=spacing_pos F.S.finite_toSet F.n_ntriv _
    have hD:Δ j⊆ball (F.w i) (spacing (F.S:Set ℂ) (F.w i)/(8*A)):=by
      change closedBall (orbitPoint Deg.d c 0 j.1.1) (spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.1.1)/(16*A))⊆_
      rw [←he]
      apply closedBall_subset_ball
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hp (show 0<A by linarith)]
    exact hD.trans (hE ▸ (hBound F i).2)
  · rintro z ⟨j,hj,rfl⟩
    have hj2:2≤j:=hj.1
    rcases eq_or_lt_of_le hj.2 with hjn|hjn
    · subst j
      let v:({j:Fin F.n // j.val≠1}):=⟨⟨0,F.n_pos⟩,by change (0:ℕ)≠1;omega⟩
      apply mem_iUnion.mpr
      refine ⟨v,?_⟩
      have he:criticalOrbit Deg.d c F.n=0:=hc.periodic.2
      rw [he]
      simpa [v] using hCent v
    · let v:({j:Fin F.n // j.val≠1}):=⟨⟨j,hjn⟩,by change j≠1;omega⟩
      exact mem_iUnion.mpr ⟨v,hCent v⟩

end GeneralMultibrot.UnboundedActualCenterCapPhysical
