/-
Private general-degree Multibrot. One-step and finite-iterate pullback
of actual ray-pair separation through the true unicritical map. A
c-free target sector has a genuine logarithmic inverse sheet through
the chosen source point, including its true boundary ray pair. This
replaces the binary half-angle argument in AL/Gr growth.
-/
module
public import GeneralMultibrot.ActualPhaseAInnerNoCut
public import GeneralMultibrot.ActualInverseSectorEveryVertex

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualOldGateArc GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualHybridAttachmentInjection GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualSeparatorPullback
set_option maxHeartbeats 2200000

/-- Actual ray-pair separation of two physical points, oriented by
the first point lying in the inward side. -/
def RaySeparates {d:ℕ} (hd:2≤d) (c y z w:ℂ) : Prop :=
  ∃A B:ℝ,A<B∧B<A+1∧A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
    z∈inside hd c y A B∧w∈outside hd c y A B

theorem raySeparates_symm {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (h:RaySeparates hd c y z w):RaySeparates hd c y w z := by
  obtain ⟨A,B,hAB,hB1,hA,hB,hz,hw⟩:=h
  have hA1:A+1∈landingAngles d hd c y:=by simpa using landingAngles_add_int hA 1
  exact ⟨B,A+1,hB1,by linarith,hB,hA1,by rwa [inside_swap],by rwa [outside_swap]⟩

theorem raySeparates_ne_left {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (h:RaySeparates hd c y z w):y≠z := by
  obtain ⟨A,B,_,_,_,_,hz,_⟩:=h
  intro he
  subst z
  exact connectedComponentIn_subset _ _ hz (Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩)

theorem raySeparates_ne_right {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (h:RaySeparates hd c y z w):y≠w :=
  raySeparates_ne_left hd (raySeparates_symm hd h)

theorem raySeparates_not_preconnected {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (hc:c∈multibrotSet d) (h:RaySeparates hd c y z w)
    {K:Set ℂ} (hK:IsPreconnected K) (hNo:Disjoint K (star d hd c y))
    (hz:z∈K) (hw:w∈K) :False := by
  obtain ⟨A,B,hAB,hB1,hA,hB,hzi,hwo⟩:=h
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hKsub:K⊆(cut hd c y A B)ᶜ:=fun z hz hG=>disjoint_left.1 hNo hz ((union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)) hG)
  have he:inside hd c y A B=connectedComponentIn (cut hd c y A B)ᶜ z:=connectedComponentIn_eq hzi
  have hwi:w∈inside hd c y A B:=by rw [he];exact hK.subset_connectedComponentIn hz hKsub hw
  exact disjoint_left.1 hDis hwi hwo

/-- A true c-free target ray sector separating the two image points
admits an actual inverse ray-pair sector separating their preimages. -/
theorem cfree_actual_separator_pullback {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (hc:c∈multibrotSet d) (hyc:y≠c)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1) (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hcU:c∉inside hd c y A B)
    (hz:criticalIter d c z∈inside hd c y A B)
    (hw:criticalIter d c w∈outside hd c y A B) :
    ∃ v:ℂ,criticalIter d c v=y∧RaySeparates hd c v z w := by
  let f:=criticalIter d c
  let U:=inside hd c y A B
  let G:=cut hd c y A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hUo,_,hDis,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hMid:physicalStrip hd c (1,(A+B)/2)∈U:=hEU ⟨(1,(A+B)/2),⟨one_pos,by constructor <;> linarith⟩,rfl⟩
  have hSC:=actual_ray_pair_sector_simplyConnected hd hc hAL hBL (connectedComponentIn_subset _ _ hMid)
  obtain ⟨L,hLd,hLe⟩:=holomorphic_log hUo hSC
    ((differentiable_id.sub_const c).differentiableOn : DifferentiableOn ℂ (fun z=>z-c) U)
    (fun x hx he=>hcU (sub_eq_zero.1 he ▸ hx))
  let g0:ℂ→ℂ:=fun x=>exp (L x/(d:ℂ))
  have hg0:ContinuousOn g0 U:=(hLd.div_const _).cexp.continuousOn
  have hdC:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hInv0(x:ℂ)(hx:x∈U):f (g0 x)=x:=by
    change criticalIter d c (exp (L x/(d:ℂ)))=x
    unfold criticalIter
    rw [←exp_nat_mul,show (d:ℂ)*(L x/(d:ℂ))=L x from by field_simp,hLe x hx]
    simp
  have hg0ne:g0 (f z)≠0:=exp_ne_zero _
  have hzPow:(z/g0 (f z))^d=1:=by
    rw [div_pow]
    have hEq:=hInv0 (f z) hz
    change (g0 (f z))^d+c=z^d+c at hEq
    rw [show (g0 (f z))^d=z^d from add_right_cancel hEq]
    have hz0:z≠0:=by
      intro e
      apply hcU
      change z^d+c∈U at hz
      rw [e,zero_pow (by omega),zero_add] at hz
      exact hz
    exact div_self (pow_ne_zero _ hz0)
  let ρ:=z/g0 (f z)
  let g:ℂ→ℂ:=fun x=>ρ*g0 x
  have hg:ContinuousOn g U:=continuousOn_const.mul hg0
  have hInv(x:ℂ)(hx:x∈U):f (g x)=x:=by
    change (ρ*g0 x)^d+c=x
    rw [mul_pow,hzPow,one_mul]
    exact hInv0 x hx
  have hgz:g (f z)=z:=div_mul_cancel₀ _ hg0ne
  obtain ⟨v,j,hv,hα,hβ,hUeq,hBij⟩:=actual_inverse_sector_of_branch hd hc hAB hB1 hA hB hyc hcU hg hInv
  let α:ℝ:=(A+j)/d
  let β:ℝ:=(B+j)/d
  let V:=inside hd c v α β
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hαβ:α<β:=div_lt_div_of_pos_right (by linarith) hD
  have hβ1:β<α+1:=by
    have he:β-α=(B-A)/(d:ℝ):=by dsimp [α,β];ring
    have hD1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    have hh:(B-A)/(d:ℝ)<1:=(div_lt_iff₀ hD).2 (by linarith)
    linarith
  have hzV:z∈V:=by
    change z∈inside hd c v ((A+j)/d) ((B+j)/d)
    change z∈connectedComponentIn (actualClosedRay hd c α v∪actualClosedRay hd c β v)ᶜ (physicalStrip hd c (1,(α+β)/2))
    rw [hUeq];exact ⟨f z,hz,hgz⟩
  have hwNot:w∉V:=fun he=>disjoint_left.1 hDis (hBij.mapsTo he) hw
  have hPa:(phaseAngle α)^d=phaseAngle A:=by rw [←phaseAngle_pow,show (d:ℝ)*α=A+j by dsimp [α];field_simp,phaseAngle_add_int]
  have hPb:(phaseAngle β)^d=phaseAngle B:=by rw [←phaseAngle_pow,show (d:ℝ)*β=B+j by dsimp [β];field_simp,phaseAngle_add_int]
  have hRayMap {s S:ℝ} (he:(phaseAngle s)^d=phaseAngle S) :
      MapsTo f (actualClosedRay hd c s v) (actualClosedRay hd c S y):=by
    rw [closedRay_phase_eq,closedRay_phase_eq]
    rintro x (hx|⟨t,ht,rfl⟩)
    · have hx':x=v:=hx;subst x;exact Or.inl hv
    · exact Or.inr ⟨(d:ℝ)*t,mul_pos hD ht,by rw [←he];exact (map_ray hd (globalChart d hd) hc (norm_phaseAngle s) ht).symm⟩
  have hwNo:w∉cut hd c v α β:=by
    rintro he
    rcases he with he|he
    · exact connectedComponentIn_subset _ _ hw (Or.inl (hRayMap hPa he))
    · exact connectedComponentIn_subset _ _ hw (Or.inr (hRayMap hPb he))
  have hαL:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 v):=by simp only [physicalStrip_eq_angle_ray];exact hα
  have hβL:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 v):=by simp only [physicalStrip_eq_angle_ray];exact hβ
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hαβ hβ1 hαL hβL
  have hwV:w∈outside hd c v α β:=(hCov.symm ▸ hwNo : w∈V∪outside hd c v α β).resolve_left hwNot
  exact ⟨v,hv,α,β,hαβ,hβ1,hα,hβ,hzV,hwV⟩

theorem actual_separator_pullback_one {d:ℕ} (hd:2≤d) {c y z w:ℂ}
    (hc:c∈multibrotSet d) (hyc:y≠c)
    (h:RaySeparates hd c y (criticalIter d c z) (criticalIter d c w)) :
    ∃ v:ℂ,criticalIter d c v=y∧RaySeparates hd c v z w := by
  obtain ⟨A,B,hAB,hB1,hA,hB,hz,hw⟩:=h
  by_cases he:c∉inside hd c y A B
  · exact cfree_actual_separator_pullback hd hc hyc hAB hB1 hA hB he hz hw
  · have hcI:c∈inside hd c y A B:=not_not.mp he
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
    obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
    have hCout:c∉inside hd c y B (A+1):=by rw [inside_swap];exact fun h=>disjoint_left.1 hDis hcI h
    have hA1:A+1∈landingAngles d hd c y:=by simpa using landingAngles_add_int hA 1
    obtain ⟨v,hv,hSep⟩:=cfree_actual_separator_pullback hd hc hyc hB1 (by linarith:A+1<B+1)
      hB hA1 hCout (by rwa [inside_swap]) (by rwa [outside_swap])
    exact ⟨v,hv,raySeparates_symm hd hSep⟩

/-- All finite separator lifts along two actual point orbits. Every
intermediate pulled marked vertex misses the critical value because
it eventually lands at an actual old periodic mark. -/
theorem actual_separator_pullback_iterate {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈RepellingInfinite d)
    {X:Set ℂ} (hX:∀x∈X,∃n,PeriodicPointOfPeriod d c x n) :
    ∀m k:ℕ,∀y z w:ℂ,(criticalIter d c)^[k] y∈X→
      RaySeparates hd c y ((criticalIter d c)^[m] z) ((criticalIter d c)^[m] w)→
      ∃v:ℂ,(criticalIter d c)^[m] v=y∧RaySeparates hd c v z w := by
  intro m
  induction m with
  | zero=>
    intro k y z w hy h
    exact ⟨y,rfl,h⟩
  | succ m ih=>
    intro k y z w hy h
    obtain ⟨n,hn⟩:=hX _ hy
    have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=k) hn.1 hn.2
    have hyc:y≠c:=by
      intro he
      have h:criticalOrbit d c 1=c:=by change (0:ℂ)^d+c=c;rw [zero_pow (by omega),zero_add]
      exact hNo 1 (h.trans he.symm)
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    obtain ⟨v,hv,hSep⟩:=actual_separator_pullback_one hd hc.1 hyc h
    have hVk:(criticalIter d c)^[k+1] v∈X:=by rw [iterate_succ_apply,hv];exact hy
    obtain ⟨u,hu,hS⟩:=ih (k+1) v z w hVk hSep
    exact ⟨u,by rw [iterate_succ_apply',hu,hv],hS⟩

end GeneralMultibrot.ActualSeparatorPullback
