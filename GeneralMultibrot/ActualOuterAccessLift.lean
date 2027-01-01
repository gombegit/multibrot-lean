/- A genuine outer access of a compact parent bush determines the
lift of the full annular strip to the normalized child-complement
cover. All access representatives agree up to an integer deck
shift, even after positive continuous reparameterization. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

structure OuterAccessLift (p R:ℂ→ℂ)(h:ℝ)(κ:ℝ→ℂ)(l:ℂ→ℂ):Prop where
  holo:DifferentiableOn ℂ l (S h)
  maps:MapsTo l (S h) (ball 0 1)
  proj:∀z∈S h,p (l z)=R z
  arc:∃ε>0,∃c:ℝ→ℂ,ContinuousOn c (Ioo 0 ε)∧
    (∀t∈Ioo 0 ε,c t∈S h∧R (c t)=κ t)∧
      Tendsto (fun t=>l (c t)) (𝓝[>] 0) (𝓝 0)

theorem actual_outer_access_lift_exists {Y X:Set ℂ}{p R:ℂ→ℂ}{N:Filter ℂ}{h:ℝ}
    (hp:Univ Y p)(hY:IsOpen Y)(hX:IsOpen X)(hXY:X⊆Y)
    (A:AF X N R h){κ:ℝ→ℂ}{ε:ℝ}(hε:0<ε)
    (hκ:ContinuousOn κ (Ico 0 ε))(hκY:MapsTo κ (Ico 0 ε) Y)
    (hκX:MapsTo κ (Ioo 0 ε) X)(h0:p 0=κ 0):
    ∃l,OuterAccessLift p R h κ l:=by
  have hI: Ioo (0:ℝ) ε⊆Ico 0 ε:=Ioo_subset_Ico_self
  have ht:ε/2∈Ioo (0:ℝ) ε:=⟨by linarith,by linarith⟩
  have hu0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  obtain ⟨γ,hγc,hγm,hγe,hγ0⟩:=actual_lift_convex hp hY (convex_Ico 0 ε) hκ hκY
    (show (0:ℝ)∈Ico 0 ε from ⟨le_rfl,hε⟩) hu0 h0
  obtain ⟨z,hz,hRz⟩:=A.surj _ (hκX ht)
  let Q:=R∘ds h
  have hQ:Univ X Q:=actual_end_disk_cover A
  have hcs:cs h z∈ball 0 1:=cs_mem A.h_pos hz
  have hQz:Q (cs h z)=κ (ε/2):=by change R (ds h (cs h z))=_;rw[ds_cs A.h_pos hz,hRz]
  obtain ⟨s,hsC,hsM,hsE,hs0⟩:=actual_lift_convex hQ hX (convex_Ioo 0 ε) (hκ.mono hI) hκX ht hcs hQz
  let c:=fun t:ℝ=>ds h (s t)
  have hcC:ContinuousOn c (Ioo 0 ε):=(ds_diff h).continuousOn.comp hsC hsM
  have hcM:∀t∈Ioo 0 ε,c t∈S h∧R (c t)=κ t:=fun t ht=>⟨ds_mem A.h_pos (hsM ht),hsE t ht⟩
  have hQY:MapsTo Q (ball 0 1) Y:=fun z hz=>hXY (hQ.maps hz)
  obtain ⟨l₀,hlD,hlM,hlE,hl0⟩:=hp.lift Q hQ.diff hQY (cs h z) hcs (γ (ε/2))
    (hγm (hI ht)) (by rw[hγe _ (hI ht),hQz])
  let l:=l₀∘cs h
  have hlD':DifferentiableOn ℂ l (S h):=hlD.comp (cs_diff A.h_pos) (fun _ hw=>cs_mem A.h_pos hw)
  have hlM':MapsTo l (S h) (ball 0 1):=fun _ hw=>hlM (cs_mem A.h_pos hw)
  have hlE':∀w∈S h,p (l w)=R w:=by
    intro w hw
    change p (l₀ (cs h w))=R w
    rw[hlE _ (cs_mem A.h_pos hw)]
    change R (ds h (cs h w))=R w
    rw[ds_cs A.h_pos hw]
  have hcz:c (ε/2)=z:=by dsimp[c];rw[hs0,ds_cs A.h_pos hz]
  have hMatch:∀t∈Ioo 0 ε,l (c t)=γ t:=local_lift_eq isPreconnected_Ioo
    (hlD'.continuousOn.comp hcC (fun t ht=>(hcM t ht).1)) (hγc.mono hI)
    (fun t ht=>hp.inj_near (mem_ball_zero_iff.1 (hlM' (hcM t ht).1)))
    (fun t ht=>by rw[hlE' _ (hcM t ht).1,(hcM t ht).2,hγe _ (hI ht)])
    ht (by rw[hcz];exact hl0)
  have hLim:Tendsto γ (𝓝[>] 0) (𝓝 0):=by
    have H:ContinuousWithinAt γ (Ioo (0:ℝ) ε) 0:=(hγc 0 ⟨le_rfl,hε⟩).mono hI
    rw[ContinuousWithinAt,hγ0,nhdsWithin_Ioo_eq_nhdsGT hε] at H
    exact H
  refine ⟨l,⟨hlD',hlM',hlE',ε,hε,c,hcC,hcM,?_⟩⟩
  exact hLim.congr' (by filter_upwards[Ioo_mem_nhdsGT hε] with t ht using (hMatch t ht).symm)

theorem actual_outer_access_lifts_translate {Y:Set ℂ}{p R:ℂ→ℂ}{N:Filter ℂ}{X:Set ℂ}{h:ℝ}
    (hp:Univ Y p)(A:AF X N R h)
    (hFib:∀z∈S h,∀w∈S h,R z=R w→∃n:ℤ,w=z+n)
    {κ:ℝ→ℂ}{l m:ℂ→ℂ}{σ:ℝ→ℝ}(hσ:Tendsto σ (𝓝[>] 0) (𝓝[>] 0))
    (L:OuterAccessLift p R h κ l)(M:OuterAccessLift p R h (κ∘σ) m):
    ∃n:ℤ,∀z∈S h,m z=l (z+n):=by
  obtain ⟨ε,hε,c,hcC,hcM,hc0⟩:=L.arc
  obtain ⟨δ,hδ,e,heC,heM,he0⟩:=M.arc
  obtain ⟨V,hVo,hV0,hInj⟩:=hp.inj_near (by simp:‖(0:ℂ)‖<1)
  have hA:∀ᶠ t:ℝ in 𝓝[>] 0,σ t∈Ioo 0 ε:=hσ (Ioo_mem_nhdsGT hε)
  have hB:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 δ:=Ioo_mem_nhdsGT hδ
  have hl:∀ᶠ t:ℝ in 𝓝[>] 0,l (c (σ t))∈V:=(hc0.comp hσ) (hVo.mem_nhds hV0)
  have hm:∀ᶠ t:ℝ in 𝓝[>] 0,m (e t)∈V:=he0 (hVo.mem_nhds hV0)
  obtain ⟨t,hct,het,hlV,hmV⟩:=
    (show ∀ᶠ t:ℝ in 𝓝[>] 0,σ t∈Ioo 0 ε∧t∈Ioo 0 δ∧l (c (σ t))∈V∧m (e t)∈V from
      by filter_upwards[hA,hB,hl,hm] with t a b c d;exact ⟨a,b,c,d⟩).exists
  have hSame:m (e t)=l (c (σ t)):=hInj hmV hlV (by
    rw[M.proj _ (heM t het).1,L.proj _ (hcM _ hct).1,(heM t het).2,(hcM _ hct).2];rfl)
  obtain ⟨n,hn⟩:=hFib _ (heM t het).1 _ (hcM _ hct).1 (by
    rw[(heM t het).2,(hcM _ hct).2];rfl)
  refine ⟨n,local_lift_eq (convex_S h).isPreconnected M.holo.continuousOn
    (L.holo.continuousOn.comp (by fun_prop) (fun z hz=>add_mem hz n))
    (fun z hz=>hp.inj_near (mem_ball_zero_iff.1 (M.maps hz))) (fun z hz=>?_)
    (heM t het).1 (by rw[←hn];exact hSame)⟩
  rw[M.proj _ hz,L.proj _ (add_mem hz n),A.per hz n]

end GeneralMultibrot.ActualNormalizedFilledEnd
