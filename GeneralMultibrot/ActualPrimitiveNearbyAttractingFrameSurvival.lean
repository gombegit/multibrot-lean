/- Actual attracting critical survival persists for general nearby
normalized Banach returns. Compact finite orbit prefix and a strict
attracting disk with all finite residues fit one original source
subdisk that the recentered proper-frame construction retains. -/
module
public import GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame
public import GeneralMultibrot.ActualPrimitiveAnyPeriodHybridLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveCenterBanachOrderRoom
open GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame GeneralMultibrot.ActualPrimitiveAnyPeriodHybridLimit
namespace GeneralMultibrot.ActualPrimitiveNearbyAttractingFrameSurvival
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_tan_iterates_joint_at {d:ℕ}{X:Set ℂ}(hX:IsOpen X)
    (q₀:Tan d X){z:ℂ}(n:ℕ)
    (hOrbit:∀i<n,(fn q₀)^[i] z∈X):
    Tendsto (fun p:Tan d X × ℂ=>(fn p.1)^[n] p.2) (𝓝 (q₀,z)) (𝓝 ((fn q₀)^[n] z)):=by
  induction n with
  |zero=>simpa using continuous_snd.continuousAt.tendsto
  |succ n ih=>
    have ht:=ih (fun i hi=>hOrbit i (by omega))
    have hN:(fn q₀)^[n] z∈X:=hOrbit n (by omega)
    simp only [iterate_succ_apply']
    exact
      ((actual_tan_eval_joint_at hX q₀ hN).tendsto.comp
        (continuous_fst.continuousAt.tendsto.prodMk_nhds ht))

theorem actual_nearby_attracting_frame_survival {d p N:ℕ}(hd:2≤d)(hp:0<p)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(q₀:Tan d X)
    (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    (hCritical:(0:ℂ)∈fill L)
    {b «λ»:ℂ}(hb:∀i<p,(fn q₀)^[i] b∈L.U)
    (hFix:(fn q₀)^[p] b=b)(hD:HasDerivAt ((fn q₀)^[p]) «λ» b)(hLambdaArg:‖«λ»‖<1)
    (hAttract:Tendsto (fun k:ℕ=>(fn q₀)^[p*k+N] 0) atTop (𝓝 b)):
    ∀ᶠ q in 𝓝 q₀,∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K:=by
  let F:=fn q₀
  have hbU:b∈L.U:=by simpa using hb 0 hp
  have hbOpen:∀ᶠ z in 𝓝 b,∀i<p,F^[i] z∈L.U:=by
    have h1(i:Fin p):∀ᶠ z in 𝓝 b,F^[i.val] z∈L.U:=by
      have hJ:=actual_tan_iterates_joint_at hX q₀ i.val
        (fun k hk=>hUX (subset_closure (hb k (hk.trans i.isLt))))
      have hT: Tendsto (fun z:ℂ=> F^[i.val] z) (𝓝 b) (𝓝 (F^[i.val] b)):=
        hJ.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
      exact hT.eventually_mem (L.Uopen.mem_nhds (hb _ i.isLt))
    have h2:∀ᶠ z in 𝓝 b,∀i:Fin p,F^[i.val] z∈L.U:=eventually_all.2 h1
    exact h2.mono (fun z hz i hi=>hz ⟨i,hi⟩)
  obtain ⟨t,ht,hT⟩:=Metric.mem_nhds_iff.1 hbOpen
  obtain ⟨R,hR,hTrap⟩:=actual_corridor_attracting_strict_disk hD hFix hLambdaArg
  let r:=min R (t/2)
  have hr:0<r:=lt_min hR (half_pos ht)
  have hResid:∀i<p,MapsTo (F^[i]) (closedBall b r) L.U:=by
    intro i hi z hz
    exact hT (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) hz) i hi
  have hStrict:MapsTo (F^[p]) (closedBall b r) (ball b r):=hTrap r hr (min_le_left _ _)
  obtain ⟨k₀,hEntry⟩:=(hAttract.eventually_mem (ball_mem_nhds b hr)).exists
  let m:=p*k₀+N
  let C:Set ℂ:=(⋃i:Fin p,F^[i.val] ''closedBall b r)∪
    (⋃i:Fin (m+1), ({F^[i.val] 0}:Set ℂ))
  have hOrbit(i:ℕ):F^[i] 0∈L.U:=hCritical i
  have hC: C⊆L.U:=by
    rintro z (hz|hz)
    · obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
      exact hResid _ i.isLt hw
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      rw[mem_singleton_iff] at hi
      exact hi ▸ hOrbit _
  have hCont(i:Fin p):ContinuousOn (F^[i.val]) (closedBall b r):=by
    intro z hz
    have hJ:=actual_tan_iterates_joint_at hX q₀ i.val
      (fun j hj=>hUX (subset_closure (hResid j (hj.trans i.isLt) hz)))
    have h : ContinuousAt (F^[i.val]) z := hJ.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact h.continuousWithinAt
  have hCC:IsCompact C:=(isCompact_iUnion (fun i=>(isCompact_closedBall b r).image_of_continuousOn (hCont i))).union
    (isCompact_iUnion fun i=>isCompact_singleton)
  have hNotEmpty:C.Nonempty:=⟨0,Or.inr (mem_iUnion.2 ⟨⟨0,by omega⟩,by simp⟩)⟩
  obtain ⟨w,hw,hMax⟩:=hCC.exists_isMaxOn hNotEmpty
    (L.source.ψd.continuousOn.norm.mono hC)
  let a₀:=‖L.source.ψ w‖
  have ha₀:0≤a₀:=norm_nonneg _
  have ha₁:a₀<1:=mem_ball_zero_iff.1 (L.source.ψb.mapsTo (hC hw))
  let r₀:ℝ:=(a₀+1)/2
  have hr₀:0<r₀:=by dsimp[r₀];linarith
  have hr₀1:r₀<1:=by dsimp[r₀];linarith
  let D:=L.source.φ ''ball (0:ℂ) r₀
  have hDopen:IsOpen D:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (L.source.φd.mono (ball_subset_ball hr₀1.le))
    (L.source.φb.injOn.mono (ball_subset_ball hr₀1.le))
  have hCD:C⊆D:=by
    intro z hz
    refine ⟨L.source.ψ z,mem_ball_zero_iff.2 ((hMax hz).trans_lt (by dsimp[r₀,a₀];linarith)),?_⟩
    exact L.source.left z (hC hz)
  have hRoom:∀ᶠ q in 𝓝 q₀,∀i:Fin p,MapsTo ((fn q)^[i.val]) (closedBall b r) D:=by
    apply eventually_all.2
    intro i
    apply (isCompact_closedBall b r).eventually_forall_of_forall_eventually
    intro z hz
    have hJ:=actual_tan_iterates_joint_at hX q₀ i.val
      (fun j hj=>hUX (subset_closure (hResid j (hj.trans i.isLt) hz)))
    exact hJ.eventually_mem (hDopen.mem_nhds (hCD (Or.inl (mem_iUnion.2 ⟨i,mem_image_of_mem _ hz⟩))))
  have hStable:∀ᶠ q in 𝓝 q₀,MapsTo ((fn q)^[p]) (closedBall b r) (ball b r):=by
    apply (isCompact_closedBall b r).eventually_forall_of_forall_eventually
    intro z hz
    have hJ:=actual_tan_iterates_joint_at hX q₀ p
      (fun j hj=>hUX (subset_closure (hResid j hj hz)))
    exact hJ.eventually_mem (isOpen_ball.mem_nhds (hStrict hz))
  have hEarly:∀ᶠ q in 𝓝 q₀,∀i:Fin (m+1),(fn q)^[i.val] 0∈D:=by
    apply eventually_all.2
    intro i
    have hJ:=actual_tan_iterates_joint_at hX q₀ i.val
      (fun j _=>hUX (subset_closure (hOrbit j)))
    have ht:=hJ.comp (continuous_id.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
    exact ht.eventually_mem (hDopen.mem_nhds (hCD (Or.inr (mem_iUnion.2 ⟨i,by simp[F]⟩))))
  have hEntry':∀ᶠ q in 𝓝 q₀,(fn q)^[m] 0∈ball b r:=by
    have hJ:=actual_tan_iterates_joint_at hX q₀ m (fun j _=>hUX (subset_closure (hOrbit j)))
    exact (hJ.comp (continuous_id.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)).eventually_mem
      (isOpen_ball.mem_nhds hEntry)
  filter_upwards[actual_recentered_nearby_proper_frame hd hX hX0 L hUX hr₀ hr₀1,
      hRoom,hStable,hEarly,hEntry'] with q hK hRoom hStable hEarly hEntry'
  obtain ⟨K,hKU,hKV,hInner⟩:=hK
  have hDU:D⊆K.U:=(image_mono ball_subset_closedBall).trans hInner
  refine ⟨K,hKU,hKV,?_⟩
  intro j
  by_cases hj:j≤m
  · exact hDU (hEarly ⟨j,by omega⟩)
  · let j':=j-m
    have hDiv:j'%p<p:=Nat.mod_lt _ hp
    have hStay:(((fn q)^[p])^[j'/p]) ((fn q)^[m] 0)∈closedBall b r:=
      ((show MapsTo ((fn q)^[p]) (closedBall b r) (closedBall b r)
        from fun z hz=>ball_subset_closedBall (hStable hz)).iterate _) (ball_subset_closedBall hEntry')
    have hFinal:=hDU (hRoom ⟨j'%p,hDiv⟩ hStay)
    change (fn q)^[j'%p] (((fn q)^[p])^[j'/p] ((fn q)^[m] 0))∈K.U at hFinal
    rw[←iterate_mul,←iterate_add_apply,Nat.mod_add_div,←iterate_add_apply] at hFinal
    have he:j'+m=j:=Nat.sub_add_cancel (by omega)
    exact he ▸ hFinal
end GeneralMultibrot.ActualPrimitiveNearbyAttractingFrameSurvival
