/- Reconstructed after workspace rollback. The earlier corresponding
actual lift-component lemmas were checked; this source needs rechecking. -/
module
public import GeneralMultibrot.ActualOuterAccessLift
public import GeneralMultibrot.ActualB8OwnRingCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedMotionLiftCompare
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000
local notation "𝔻" => ball (0:ℂ) 1

/-- The marked strip image is open, by the actual regular physical
projection (the global covering need not be injective). -/
theorem actual_outer_lift_image_open {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)
    (hd:DifferentiableOn ℂ l (S A.h))(hm:MapsTo l (S A.h) 𝔻)
    (he:∀z∈S A.h,p (l z)=A.P z):IsOpen (l '' S A.h):=by
  apply actual_regular_open_image (isOpen_S A.h) hd
  intro z hz hD
  have h1:HasDerivAt (p∘l) (deriv p (l z)*deriv l z) z :=
    ((hp.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt).comp z
       ((hd.differentiableAt ((isOpen_S A.h).mem_nhds hz)).hasDerivAt)
  have hEq:p∘l=ᶠ[𝓝 z] A.P := Filter.eventually_of_mem ((isOpen_S A.h).mem_nhds hz) (fun w hw=>he _ hw)
  have h2:=h1.congr_of_eventuallyEq hEq.symm
  exact A.chart.af.deriv_ne z hz (by rw[h2.deriv,hD,mul_zero])

/-- Every physical inverse image of the chosen annulus admits its own
whole-strip lift. An overlap of two such lift images implies equality
by genuine integer fibers and local covering uniqueness. -/
theorem actual_outer_lift_images_disjoint_or_eq {Y W K:Set ℂ}{p l r:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)
    (hle:∀z∈S A.h,p (l z)=A.P z)
    (hr:DifferentiableOn ℂ r (S A.h))(hrm:MapsTo r (S A.h) 𝔻)
    (hre:∀z∈S A.h,p (r z)=A.P z)
    {a b:ℂ}(ha:a∈S A.h)(hb:b∈S A.h)(h:l a=r b):
    l '' S A.h=r '' S A.h:=by
  obtain ⟨n,hn⟩:=A.fibers _ ha _ hb (by rw[←hle _ ha,←hre _ hb,h])
  have H:∀z∈S A.h,l z=r (z+n):=
    local_lift_eq (convex_S A.h).isPreconnected hl.continuousOn
      (hr.continuousOn.comp (by fun_prop) (fun z hz=>add_mem hz n))
      (fun z hz=>hp.inj_near (mem_ball_zero_iff.1 (hlm hz)))
      (fun z hz=>by rw[hle _ hz,hre _ (add_mem hz n),A.chart.af.per hz n])
      ha (by rw[←hn];exact h)
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨z+n,add_mem hz n,(H _ hz).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hz':z-(n:ℂ)∈S A.h:=by simpa[sub_eq_add_neg] using add_mem hz (-n)
    exact ⟨z-n,hz',by rw[H _ hz',sub_add_cancel]⟩

theorem actual_outer_lift_image_component {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)(hWY:W\K⊆Y)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)
    (hle:∀z∈S A.h,p (l z)=A.P z)
    {z:ℂ}(hz:z∈S A.h):
    l '' S A.h=connectedComponentIn (𝔻∩p⁻¹' (W\K)) (l z):=by
  let U:=l '' S A.h
  let V:=𝔻∩p⁻¹' (W\K)
  have hU:U⊆V:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨hlm hw,?_⟩
    change p (l w)∈W\K
    rw [hle _ hw]
    exact A.chart.af.maps hw
  have hUo:IsOpen U:=actual_outer_lift_image_open hp A hl hlm hle
  have hUc:IsPreconnected U:=(convex_S A.h).isPreconnected.image _ hl.continuousOn
  have hV:∀x∈V,∃r:ℂ→ℂ,DifferentiableOn ℂ r (S A.h)∧MapsTo r (S A.h) 𝔻∧
      (∀w∈S A.h,p (r w)=A.P w)∧x∈r '' S A.h∧r '' S A.h⊆V:=by
    intro x hx
    obtain ⟨w,hw,hwx⟩:=A.chart.af.surj _ hx.2
    let Q:=A.P∘ds A.h
    have hQ:=actual_end_disk_cover A.chart.af
    have hcw:cs A.h w∈𝔻:=cs_mem A.chart.af.h_pos hw
    have hQw:Q (cs A.h w)=p x:=by change A.P (ds A.h (cs A.h w))=p x;rw[ds_cs A.chart.af.h_pos hw,hwx]
    obtain ⟨f,hfd,hfm,hfe,hfx⟩:=hp.lift Q hQ.diff (hQ.maps.mono_right hWY) _ hcw x hx.1 hQw.symm
    let r:=f∘cs A.h
    have hrm:MapsTo r (S A.h) 𝔻:=fun z hz=>hfm (cs_mem A.chart.af.h_pos hz)
    have hre:∀z∈S A.h,p (r z)=A.P z:=by
      intro z hz
      change p (f (cs A.h z))=A.P z
      rw[hfe _ (cs_mem A.chart.af.h_pos hz)]
      change A.P (ds A.h (cs A.h z))=A.P z
      rw[ds_cs A.chart.af.h_pos hz]
    exact ⟨r,hfd.comp (cs_diff A.chart.af.h_pos) (fun _ hz=>cs_mem A.chart.af.h_pos hz),hrm,hre,
      ⟨w,hw,hfx⟩,by
        rintro _ ⟨z,hz,rfl⟩
        refine ⟨hrm hz,?_⟩
        change p (r z)∈W\K
        rw [hre _ hz]
        exact A.chart.af.maps hz⟩
  have hVo:IsOpen (V\U):=by
    rw[isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨r,hrd,hrm,hre,hrx,hrV⟩:=hV x hx.1
    have hNo:Disjoint (r '' S A.h) U:=by
      apply disjoint_left.2
      intro v hv hu
      obtain ⟨a,ha,hav⟩:=hu
      obtain ⟨b,hb,hbv⟩:=hv
      have E:=actual_outer_lift_images_disjoint_or_eq hp A hl hlm hle hrd hrm hre ha hb (hav.trans hbv.symm)
      apply hx.2
      change x∈l '' S A.h
      rw [E]
      exact hrx
    exact mem_of_superset ((actual_outer_lift_image_open hp A hrd hrm hre).mem_nhds hrx)
      (fun v hv=>⟨hrV hv,fun hu=>disjoint_left.1 hNo hv hu⟩)
  have hSeed:l z∈U:=mem_image_of_mem _ hz
  refine le_antisymm (hUc.subset_connectedComponentIn hSeed hU) ?_
  have hCc:=isPreconnected_connectedComponentIn (F:=V) (x:=l z)
  have hCover:connectedComponentIn V (l z)⊆U∪(V\U):=by
    intro w hw;by_cases H:w∈U;exact Or.inl H;exact Or.inr ⟨connectedComponentIn_subset _ _ hw,H⟩
  exact hCc.subset_left_of_subset_union hUo hVo (disjoint_left.2 fun _ hx hy=>hy.2 hx)
    hCover ⟨l z,mem_connectedComponentIn (hU hSeed),hSeed⟩

theorem actual_same_outer_lift_along_path {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)(hWY:W\K⊆Y)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)
    (hle:∀z∈S A.h,p (l z)=A.P z)
    {ι:Type*}[TopologicalSpace ι]{X:Set ι}(hX:IsPreconnected X)
    {g:ι→ℂ}(hg:ContinuousOn g X)(hgm:MapsTo g X 𝔻)
    (hge:∀x∈X,p (g x)∈W\K)
    {a:ι}(ha:a∈X){z:ℂ}(hz:z∈S A.h)(hEq:g a=l z):
    MapsTo g X (l '' S A.h):=by
  rw[actual_outer_lift_image_component hp A hWY hl hlm hle hz,←hEq]
  exact fun x hx=>(hX.image _ hg).subset_connectedComponentIn (mem_image_of_mem _ ha)
    (by rintro _ ⟨t,ht,rfl⟩;exact ⟨hgm ht,hge t ht⟩) (mem_image_of_mem _ hx)

end GeneralMultibrot.ActualNormalizedFilledEnd
