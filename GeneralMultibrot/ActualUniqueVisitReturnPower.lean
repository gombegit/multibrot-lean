/- Exact degree-d normal form of the true return on an arbitrary
physical phase component when its target meets exactly one possible
critical orbit time and the component contains an actual critical
point. The target need only be open, connected, bounded and full. -/
module
public import GeneralMultibrot.ActualUniqueVisitCriticalFiber
public import GeneralMultibrot.ActualRoundInsideConnected
public import GeneralMultibrot.ActualAKLSReturnDiskPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ProperDiskPower GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualComponentVisitDegree
open GeneralMultibrot.ActualProperIterateCriticalCountCore
open GeneralMultibrot.ActualUniqueVisitCriticalFiber
open GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualUniqueVisitCriticalFiber
set_option maxHeartbeats 5000000

theorem actual_regular_unique_visit_degree {d n J:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hOnly:∀j:ℕ,0<j → j≤n → (criticalIter d c)^[j] 0∈V → j=J)
    {a:ℂ}(ha:(criticalIter d c)^[n] a∈V)
    {b:ℂ}(hb:b∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a)
    (hCrit:deriv ((criticalIter d c)^[n]) b=0)
    {y:ℂ}(hy:y∈V)(hReg:∀j:ℕ,0<j → j≤n → (criticalIter d c)^[j] 0≠y):
    Nat.card {z:ℂ//z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a∧
      (criticalIter d c)^[n] z=y}=d:=by
  obtain ⟨k,Q,hCard,hQV,hCritQ,hFib⟩:=component_critical_count hd c hVo hVc hVb hVf n ha
  have hK:1≤k:= (Finset.card_pos.2 ⟨_,hCritQ _ hb hCrit⟩).trans_le hCard
  have hN:=hFib y hy hReg
  have hVisit:visitCount d c V n≤1:=visitCount_le_one_of_unique
    (fun i j hi hiN hj hjN hI hJ=>(hOnly i hi hiN hI).trans (hOnly j hj hjN hJ).symm)
  have hB:=actual_component_degree_visit_bound hd c hVo hVc hVb hVf n ha y hy
  have hUp:d^k≤d:=by rw [←hN];exact hB.trans ((pow_le_pow_right₀ (by omega) hVisit).trans (pow_one d).le)
  rw [hN]
  exact hUp.antisymm (by simpa using pow_le_pow_right₀ (by omega:d≥1) hK)

theorem actual_preimage_component_compact_restriction {d n:ℕ}(hd:2≤d)(c:ℂ)
    {V T:Set ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hT:IsCompact T)(hTV:T⊆V)(a:ℂ):
    IsCompact (connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a∩((criticalIter d c)^[n])⁻¹' T):=by
  let F:=((criticalIter d c)^[n])
  let U:=connectedComponentIn (F⁻¹'V) a
  have hF:=return_continuous d c n
  have hUb:IsBounded U:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  have he:U∩F⁻¹'T=closure U∩F⁻¹'T:=by
    refine inter_subset_inter_left _ subset_closure |>.antisymm ?_
    intro z hz
    refine ⟨?_,hz.2⟩
    by_contra hn
    exact actual_preimage_component_frontier_off hF hV a z hz.1 hn (hTV hz.2)
  change IsCompact (U∩F⁻¹'T)
  rw [he]
  exact hUb.isCompact_closure.inter_right (hT.isClosed.preimage hF)

theorem actual_unique_visit_return_disk_power {d n J:ℕ}(hd:2≤d)(c:ℂ){V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hJ:0<J)(hJn:J≤n)
    (hOnly:∀j:ℕ,0<j → j≤n → (criticalIter d c)^[j] 0∈V → j=J)
    {a:ℂ}(ha:(criticalIter d c)^[n] a∈V)
    {b:ℂ}(hb:b∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a)
    (hCrit:(criticalIter d c)^[n-J] b=0):
    let U:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a
    ∃ C₁:DiskCoordinates U b,∃ C₂:DiskCoordinates V ((criticalIter d c)^[n] b),
    ∃ω:ℂ,‖ω‖=1∧∀z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n] (C₁.φ z))=ω*z^d:=by
  intro U
  let F:=((criticalIter d c)^[n])
  let D:=ball (0:ℂ) 1
  have hM:MapsTo F U V:=connectedComponentIn_subset _ _
  have hbV:F b∈V:=hM hb
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hUb:IsBounded U:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hVo hVb hVf
  have hUs:=actual_full_target_simplyConnected hUo hUc hUb hUf ⟨b,hb⟩
  have hVs:=actual_full_target_simplyConnected hVo hVc hVb hVf ⟨F b,hbV⟩
  obtain ⟨C₁⟩:=actual_disk_coordinates hUo hUs hUb hb
  obtain ⟨C₂⟩:=actual_disk_coordinates hVo hVs hVb hbV
  let g:ℂ→ℂ:=fun z=>C₂.ψ (F (C₁.φ z))
  have hF:=LittleCycleDynamics.iterate_holo d c n
  have hgD:DifferentiableOn ℂ g D:=
    C₂.ψd.comp (hF.differentiableOn.comp C₁.φd (mapsTo_univ _ _))
      (fun z hz=>hM (C₁.φb.mapsTo hz))
  have hgM:MapsTo g D D:=fun z hz=>C₂.ψb.mapsTo (hM (C₁.φb.mapsTo hz))
  have hg0:g 0=0:=by dsimp[g];rw [C₁.φ0,C₂.ψ0]
  have hUnique:∀z∈D,g z=0→z=0:=by
    intro z hz hzg
    have he:F (C₁.φ z)=F b:=C₂.ψb.injOn (hM (C₁.φb.mapsTo hz)) hbV (hzg.trans C₂.ψ0.symm)
    have hφ:=actual_unique_visit_critical_fiber hd c hVo hVb hVf hJ hJn hOnly ha hb hCrit
      _ (C₁.φb.mapsTo hz) he
    rw [←C₁.right z hz,hφ,C₁.ψ0]
  have hProper:∀t∈Ioo (0:ℝ) 1,IsCompact (D∩g⁻¹'closedBall 0 t):=by
    intro t ht
    let K:=C₂.φ '' closedBall 0 t
    have hK:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn
      (C₂.φd.continuousOn.mono (closedBall_subset_ball ht.2))
    have hKV:K⊆V:=by rintro _ ⟨z,hz,rfl⟩;exact C₂.φb.mapsTo (closedBall_subset_ball ht.2 hz)
    let T:=U∩F⁻¹'K
    have hT:IsCompact T:=actual_preimage_component_compact_restriction hd c hVo hVb hK hKV a
    have he:C₁.ψ '' T=D∩g⁻¹'closedBall 0 t:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨C₁.ψb.mapsTo hw.1,?_⟩
        obtain ⟨u,hu,he⟩:=hw.2
        change C₂.ψ (F (C₁.φ (C₁.ψ w)))∈closedBall 0 t
        rw [C₁.left w hw.1,←he,C₂.right u (closedBall_subset_ball ht.2 hu)]
        exact hu
      · rintro ⟨hz,hzg⟩
        refine ⟨C₁.φ z,⟨C₁.φb.mapsTo hz,?_⟩,C₁.right z hz⟩
        refine ⟨g z,hzg,?_⟩
        change C₂.φ (C₂.ψ (F (C₁.φ z)))=F (C₁.φ z)
        exact C₂.left _ (hM (C₁.φb.mapsTo hz))
    rw [←he]
    exact hT.image_of_continuousOn (C₁.ψd.continuousOn.mono inter_subset_left)
  obtain ⟨k,hk,ω,hω,hPower⟩:=proper_disk_single_zero_power hgD hgM hg0 hUnique hProper
  have hCritD:deriv F b=0:=(iterate_deriv_zero_iff hd c b n).2 ⟨n-J,by omega,hCrit⟩
  have hReg:∃y∈V,y∉PolynomialCovering.criticalValueSet d c n:=by
    by_contra! H
    obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.1 hVo (F b) hbV
    have hSub:ball (F b) r⊆PolynomialCovering.criticalValueSet d c n:=fun z hz=>H z (hB hz)
    have hs:(PolynomialCovering.criticalValueSet d c n).Finite:=(Set.finite_Icc 1 n).image _
    have H':=measure_mono (μ:=(MeasureTheory.volume:MeasureTheory.Measure ℂ)) hSub
    rw [hs.measure_zero _] at H'
    exact (not_le_of_gt (measure_ball_pos MeasureTheory.volume _ hr)) H'
  obtain ⟨y,hyV,hyReg⟩:=hReg
  let w:=C₂.ψ y
  have hwD:w∈D:=C₂.ψb.mapsTo hyV
  have hReg':∀j:ℕ,0<j → j≤n → (criticalIter d c)^[j] 0≠y:=fun j hj hjn H=>
    hyReg ⟨j,⟨hj,hjn⟩,H⟩
  have hw0:w≠0:=by
    intro H
    have hY:y=F b:=C₂.ψb.injOn hyV hbV (H.trans C₂.ψ0.symm)
    have hEq:F b=(criticalIter d c)^[J] 0:=by
      rw [←hCrit,←iterate_add_apply,show J+(n-J)=n by omega]
    exact hReg' J hJ hJn (hEq.symm.trans hY.symm)
  have hω0:ω≠0:=norm_pos_iff.1 (by rw [hω];exact one_pos)
  let S:={z:ℂ//z∈D∧g z=w}
  let T:={z:ℂ//z∈U∧F z=y}
  have hMaps(z:S):F (C₁.φ z)=y:=by
    apply C₂.ψb.injOn (hM (C₁.φb.mapsTo z.2.1)) hyV
    exact z.2.2
  let e:S→T:=fun z=>⟨C₁.φ z,C₁.φb.mapsTo z.2.1,hMaps z⟩
  have heI:Injective e:=fun z z' h=>Subtype.ext
    (C₁.φb.injOn z.2.1 z'.2.1 (congrArg Subtype.val h))
  have heS:Surjective e:=by
    intro z
    let u:=C₁.ψ z
    have hu:u∈D:=C₁.ψb.mapsTo z.2.1
    have hug:g u=w:=by
      change C₂.ψ (F (C₁.φ (C₁.ψ z)))=C₂.ψ y
      rw [C₁.left z z.2.1,z.2.2]
    exact ⟨⟨u,hu,hug⟩,Subtype.ext (C₁.left z z.2.1)⟩
  have hST:Nat.card S=Nat.card T:=Nat.card_congr (Equiv.ofBijective e ⟨heI,heS⟩)
  have hTc:Nat.card T=d:=actual_regular_unique_visit_degree hd c hVo hVc hVb hVf hOnly ha hb hCritD hyV hReg'
  have hEq(z:ℂ):(z∈D∧g z=w)↔z^k=w/ω:=by
    constructor
    · rintro ⟨hz,he⟩
      have hh:=hPower hz
      rw [he] at hh
      exact (eq_div_iff hω0).mpr (by rw [mul_comm];exact hh.symm)
    · intro he
      have hn:‖z‖^k=‖w‖:=by rw [←norm_pow,he,norm_div,hω,div_one]
      have hz:z∈D:=by
        rw [mem_ball_zero_iff]
        by_contra! hh
        have hw1:‖w‖<1:=mem_ball_zero_iff.mp hwD
        linarith [one_le_pow₀ hh (n:=k)]
      refine ⟨hz,?_⟩
      rw [hPower hz]
      change ω*z^k=w
      rw [he,mul_comm,div_mul_cancel₀ _ hω0]
  have hSc:Nat.card S=k:=(Nat.card_congr (Equiv.subtypeEquivRight hEq)).trans
    (powerFiber_natCard k hk (w/ω) (div_ne_zero hw0 hω0))
  have he:k=d:=hSc.symm.trans (hST.trans hTc)
  exact ⟨C₁,C₂,ω,hω,fun z hz=>(hPower hz).trans (congrArg (fun m:ℕ=>ω*z^m) he)⟩

end GeneralMultibrot.ActualUniqueVisitCriticalFiber
