/- Transport a literal access along the genuine normalized return.
The source ray germ is pinned by the actual basepoint of the full
inverse-power lift, not by an arbitrary independent root. The
positive reparameterization preserves the exact chosen access. -/
module
public import GeneralMultibrot.ActualOuterReturnMarkedDegree
public import GeneralMultibrot.ActualParentOuterFunnelFactor
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_outer_strip_lift_seed {Y X:Set ℂ}{N:Filter ℂ}
    {p R:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(A:AF X N R h)(hXY:X⊆Y)
    {a u:ℂ}(ha:a∈S h)(hu:u∈ball (0:ℂ) 1)(he:p u=R a):
    ∃l:ℂ→ℂ,DifferentiableOn ℂ l (S h)∧MapsTo l (S h) (ball 0 1)∧
      (∀z∈S h,p (l z)=R z)∧l a=u:=by
  let Q:=R∘ds h
  have hQ:=actual_end_disk_cover A
  have haC:cs h a∈ball 0 1:=cs_mem A.h_pos ha
  have hQY:MapsTo Q (ball 0 1) Y:=fun z hz=>hXY (hQ.maps hz)
  have h0:p u=Q (cs h a):=by change p u=R (ds h (cs h a));rw[ds_cs A.h_pos ha,he]
  obtain ⟨l,hd,hm,heq,hPin⟩:=hp.lift Q hQ.diff hQY (cs h a) haC u hu h0
  refine ⟨l∘cs h,hd.comp (cs_diff A.h_pos) (fun z hz=>cs_mem A.h_pos hz),
    hm.comp (fun z hz=>cs_mem A.h_pos hz),?_,hPin⟩
  intro z hz
  change p (l (cs h z))=R z
  rw[heq _ (cs_mem A.h_pos hz)]
  change R (ds h (cs h z))=R z
  rw[ds_cs A.h_pos hz]

theorem actual_outer_access_return_step {d:ℕ}(hd:0<d){Y K:Set ℂ}{p:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates (ball (0:ℂ) 1) K)(h0:(0:ℂ)∈K)
    (hXY:ball (0:ℂ) 1\K⊆Y)
    {V G f:ℂ→ℂ}{a':ℂ}(ha':a'≠0)
    (hV:DifferentiableOn ℂ V (ball 0 1))(hV0:V 0=a')
    (hVm:MapsTo V (ball 0 1) (ball 0 1))
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hPow:∀z∈ball (0:ℂ) 1,(V z)^d=p z)
    (hComp:∀z∈ball (0:ℂ) 1,p (G z)=f (V z))
    (hfd:DifferentiableOn ℂ f (ball (0:ℂ) 1))(hF0:f 0∈K)
    (hSimple:deriv f 0≠0)(hUnique:∀z∈ball (0:ℂ) 1,f z=f 0→z=0)
    (hF:∀w∈ball (0:ℂ) 1,w^d∈ball (0:ℂ) 1\K→f w∈ball (0:ℂ) 1\K)
    {κ₁ κ₂:ℝ→ℂ}{l₁ l₂:ℂ→ℂ}
    (L:OuterAccessLift p A.P A.h κ₁ l₁)(N:OuterAccessLift p A.P A.h κ₂ l₂)
    {x:ℝ→ℂ}{σ:ℝ→ℝ}{ε:ℝ}(hε:0<ε)(hx:ContinuousOn x (Ico 0 ε))(hx0:x 0=a')
    (hσ:Tendsto σ (𝓝[>] 0) (𝓝[>] 0))
    (hPhys:∀t∈Ioo 0 ε,(x t)^d=κ₂ t∧f (x t)=κ₁ (σ t)):
    ∃Φ:ℂ→ℂ,DifferentiableOn ℂ Φ (S A.h)∧MapsTo Φ (S A.h) (S A.h)∧
      (∀z∈S A.h, G (l₂ z)=l₁ (Φ z))∧
      (∀z∈S A.h, Φ (z+(d:ℂ))=Φ z+1):=by
  let X:=V∘l₂
  have hXd:DifferentiableOn ℂ X (S A.h):=hV.comp N.holo N.maps
  have hXm:MapsTo X (S A.h) (ball 0 1):=hVm.comp N.maps
  have hXP:∀z∈S A.h,(X z)^d=A.P z:=fun z hz=>(hPow _ (N.maps hz)).trans (N.proj _ hz)
  have hXF:MapsTo (f∘X) (S A.h) (ball (0:ℂ) 1\K):=
    fun z hz=>hF _ (hXm hz) (hXP z hz ▸ A.chart.af.maps hz)
  obtain ⟨T,Td,Tm,Te,Tp⟩:=actual_outer_return_marked_degree hd A h0 hXd hXm hXP hfd hF0 hSimple hUnique hXF
  let a:ℂ:=(A.h/2:ℝ)*I
  have ha:a∈S A.h:=by simp[a,S,A.chart.af.h_pos]
  obtain ⟨m,md,mm,me,m0⟩:=actual_outer_strip_lift_seed hp A.chart.af hXY (Tm ha) (hGm (N.maps ha))
    (by rw[hComp _ (N.maps ha),Te _ ha];rfl)
  have hRel:∀z∈S A.h,G (l₂ z)=m (T z):=local_lift_eq (convex_S _).isPreconnected
    (hG.comp N.holo N.maps).continuousOn (md.comp Td Tm).continuousOn
    (fun z hz=>hp.inj_near (mem_ball_zero_iff.1 (hGm (N.maps hz))))
    (fun z hz=>by rw[hComp _ (N.maps hz),me _ (Tm hz),Te _ hz];rfl)
    ha m0.symm
  obtain ⟨η,hη,c,hcC,hcM,hc0⟩:=N.arc
  have hxlim:Tendsto x (𝓝[>] 0) (𝓝 a'):=by
    have H:ContinuousWithinAt x (Ioo (0:ℝ) ε) 0:=(hx 0 ⟨le_rfl,hε⟩).mono Ioo_subset_Ico_self
    rw[ContinuousWithinAt,hx0,nhdsWithin_Ioo_eq_nhdsGT hε] at H
    exact H
  have hVlim:Tendsto (fun t=>V (l₂ (c t))) (𝓝[>] 0) (𝓝 a'):=by
    have H:=((hV.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto).comp hc0
    rwa[hV0] at H
  have hDer:HasStrictDerivAt (fun z:ℂ=>z^d) ((d:ℂ)*a'^(d-1)) a':=by
    change HasStrictDerivAt ((id:ℂ→ℂ)^d) ((d:ℂ)*a'^(d-1)) a'
    simpa only[mul_one,id_eq] using (hasStrictDerivAt_id a').pow d
  have hDn:((d:ℂ)*a'^(d-1))≠0:=mul_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt hd)) (pow_ne_zero _ ha')
  let e:OpenPartialHomeomorph ℂ ℂ:= (hDer.hasStrictFDerivAt_equiv hDn).toOpenPartialHomeomorph _
  have haE:a'∈e.source:=(hDer.hasStrictFDerivAt_equiv hDn).mem_toOpenPartialHomeomorph_source
  have hI:InjOn (fun z:ℂ=>z^d) e.source:=e.injOn
  have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,x t=V (l₂ (c t)):=by
    filter_upwards[Ioo_mem_nhdsGT hε,Ioo_mem_nhdsGT hη,hxlim (e.open_source.mem_nhds haE),
      hVlim (e.open_source.mem_nhds haE)] with t ht htc hxE hvE
    apply hI hxE hvE
    change (x t)^d=(V (l₂ (c t)))^d
    rw[(hPhys _ ht).1,hPow _ (N.maps (hcM t htc).1),N.proj _ (hcM t htc).1,(hcM t htc).2]
  have hEvEq:∀ᶠ t:ℝ in 𝓝[>] 0,A.P (T (c t))=(κ₁∘σ) t:=by
    filter_upwards[Ioo_mem_nhdsGT hε,Ioo_mem_nhdsGT hη,hEv] with t ht htc he
    rw[Te _ (hcM t htc).1]
    change f (V (l₂ (c t)))=κ₁ (σ t)
    rw[←he,(hPhys _ ht).2]
  obtain ⟨τ,hτ,hτE⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hEvEq
  let r:=min τ η
  have hr:0<r:=lt_min hτ hη
  have hSub:Ioo (0:ℝ) r⊆Ioo 0 η:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hGlim:Tendsto (fun t=>G (l₂ (c t))) (𝓝[>] 0) (𝓝 0):=by
    have H:=((hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto).comp hc0
    rwa[hG0] at H
  have M:OuterAccessLift p A.P A.h (κ₁∘σ) m:=by
    refine ⟨md,mm,me,r,hr,T∘c,Td.continuousOn.comp (hcC.mono hSub) (fun t ht=>(hcM t (hSub ht)).1),?_,?_⟩
    · intro t ht
      exact ⟨Tm (hcM t (hSub ht)).1,hτE ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩⟩
    · exact hGlim.congr' (by filter_upwards[Ioo_mem_nhdsGT hη] with t ht using hRel _ (hcM t ht).1)
  obtain ⟨n,hn⟩:=actual_outer_access_lifts_translate hp A.chart.af A.fibers hσ L M
  let Φ:ℂ→ℂ:=fun z=>T z+n
  refine ⟨Φ,Td.add_const _,fun z hz=>add_mem (Tm hz) n,?_,?_⟩
  · intro z hz
    exact (hRel z hz).trans (hn _ (Tm hz))
  · intro z hz
    change T (z+(d:ℂ))+n=T z+n+1
    rw[Tp z hz]
    ring

end GeneralMultibrot.ActualNormalizedFilledEnd
