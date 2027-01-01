/- Literal signed one-turn class in the true local host ring.
Use the genuine universal path lift, global integer fibers,
and the normalized exterior logarithmic increment to identify
the EXACT deck shift, then a convex horizontal-strip homotopy.
This is not an abelian winding-only inference in a many-hole domain. -/
module
public import GeneralMultibrot.ActualB13CharacteristicCapActualChildRing
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.ActualAnnularMarkedInclusion
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.UnboundedPLYEnclosingLoop (log_increment_int)
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4200000

theorem actual_ring_closed_pinned_lift
    {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    {a:ℂ}{g:ℝ→ℂ}(G:FullPath (U\K) a a g)
    {z:ℂ}(hz:z∈S A.h)(he:A.P z=a):
    ∃l:ℝ→ℂ,∃k:ℤ,FullPath (S A.h) z (z+k) l∧
      ∀t∈I₁,A.P (l t)=g t:=by
  let D:=I₁
  letI:ContractibleSpace D:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,zI⟩
  letI:LocallyPathConnectedSpace D:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let γ:C(D,↥(U\K)):=⟨fun t=>⟨g t,G.2.1 t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp G.1).subtype_mk _⟩
  let w:S A.h:=⟨z,hz⟩
  have hw:(A.chart.af.maps.restrict) w=γ ⟨0,zI⟩:=Subtype.ext (he.trans G.2.2.1.symm)
  obtain ⟨L,⟨h0,hL⟩,_⟩:=(A.chart.af.actual_cover (hU.sdiff hK.isClosed)).existsUnique_continuousMap_lifts
    γ ⟨0,zI⟩ w hw
  classical
  let l:ℝ→ℂ:=fun t=>if ht:t∈D then (L ⟨t,ht⟩:ℂ) else z
  have hval(t:ℝ)(ht:t∈D):l t=L ⟨t,ht⟩:=dif_pos ht
  have hLc:ContinuousOn l I₁:=by
    rw[continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun t=>(hval t t.2).symm
  have hLm:MapsTo l I₁ (S A.h):=fun t ht=>by rw[hval t ht];exact (L _).2
  have hLp:∀t∈I₁,A.P (l t)=g t:=by
    intro t ht
    rw[hval t ht]
    exact congrArg Subtype.val (congrFun hL ⟨t,ht⟩)
  have hL0:l 0=z:=by rw[hval _ zI];exact congrArg Subtype.val h0
  have he':A.P z=A.P (l 1):=by rw[hLp _ oI,G.2.2.2,he]
  obtain ⟨k,hk⟩:=A.fibers z hz (l 1) (hLm oI) he'
  exact ⟨l,k,⟨hLc,hLm,hL0,hk⟩,hLp⟩

theorem actual_ring_lift_deck_exact_wind
    {U K:Set ℂ}(A:RingCoordinates U K){z b:ℂ}(hb:b∈K){k:ℤ}
    {l g:ℝ→ℂ}(L:FullPath (S A.h) z (z+k) l)
    (hProj:∀t∈I₁,A.P (l t)=g t):
    wind g b=-(k:ℂ):=by
  let E:=A.exteriorPair
  obtain ⟨lam,hLam,hInf⟩:=E.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment E.phi_diff
    (fun w hw he=>E.phi_maps hw (he ▸ hb)) hLam hInf
  obtain ⟨B,hBd,hBe,hBp⟩:=A.chart.log_mark
  have hBm:MapsTo B (S A.h) half:=fun w hw=>by
    have h:=E.theta_maps (A.chart.af.maps hw).2
    change 1<‖A.theta (A.P w)‖ at h
    rwa[←hBe w hw,norm_exp,Real.one_lt_exp_iff] at h
  let Z:=M∘B∘l
  have hZc:ContinuousOn Z I₁:=(hMd.continuousOn.comp hBd.continuousOn hBm).comp L.1 L.2.1
  have hExp:∀t∈I₁,exp (Z t)=g t-b:=by
    intro t ht
    have hw:=L.2.1 ht
    change exp (M (B (l t)))=g t-b
    rw[hMe _ (hBm hw),hBe _ hw,E.right _ (A.chart.af.maps hw).2,hProj _ ht]
  have hz:z∈S A.h:=by rw[←L.2.2.1];exact L.2.1 zI
  have hΔ:Z 1-Z 0=-(k:ℂ)*(2*π*I):=by
    change M (B (l 1))-M (B (l 0))=_
    rw[L.2.2.1,L.2.2.2,log_period_int hBp hz k]
    have hs:B z∈half:=hBm hz
    rw[show B z-(k:ℂ)*(2*π*I)=B z+((-k:ℤ):ℂ)*(2*π*I) by push_cast;ring,
      log_increment_int hMp hs (-k)]
    push_cast
    ring
  have hW:=wind_eq hZc hExp
  rw[hΔ] at hW
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -hW

theorem actual_ring_closed_class_horizontal_turn
    {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    {a b:ℂ}(hb:b∈K){g:ℝ→ℂ}(G:FullPath (U\K) a a g):
    ∃z∈S A.h,∃k:ℤ,A.P z=a∧wind g b=-(k:ℂ)∧
      Lnd (U\K) g (fun t:ℝ=>A.P (z+(k:ℂ)*(t:ℂ))):=by
  have ha:a∈U\K:=by rw[←G.2.2.1];exact G.2.1 zI
  obtain ⟨z,hz,he⟩:=A.chart.af.surj _ ha
  obtain ⟨l,k,hL,hProj⟩:=actual_ring_closed_pinned_lift hU hK A G hz he
  have hw:=actual_ring_lift_deck_exact_wind A hb hL hProj
  let r:ℝ→ℂ:=fun t=>z+(k:ℂ)*(t:ℂ)
  have hR:FullPath (S A.h) z (z+k) r:=by
    refine ⟨(show Continuous r by dsimp[r];fun_prop).continuousOn,?_,by simp[r],by simp[r]⟩
    intro t ht
    change 0<(r t).im∧(r t).im<A.h
    simpa[r,add_im,mul_im] using (show 0<z.im∧z.im<A.h from hz)
  have hc:=actual_convex_projection_class (convex_S _) A.chart.af.diff.continuousOn A.chart.af.maps hL hR
  refine ⟨z,hz,k,he,hw,hc.congr (fun t ht=>hProj t ht) (fun _ _=>rfl)⟩

theorem actual_ring_unit_winding_one_native_turn
    {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    {a b:ℂ}(hb:b∈K){g:ℝ→ℂ}(G:FullPath (U\K) a a g)
    (hWind:wind g b=1∨wind g b= -1):
    ∃z∈S A.h,∃k:ℤ,(k=1∨k= -1)∧A.P z=a∧
      Lnd (U\K) g (fun t:ℝ=>A.P (z+(k:ℂ)*(t:ℂ))):=by
  obtain ⟨z,hz,k,he,hw,hClass⟩:=actual_ring_closed_class_horizontal_turn hU hK A hb G
  refine ⟨z,hz,k,?_,he,hClass⟩
  rcases hWind with h|h
  · right
    have hk:((k:ℂ))=(-1:ℂ):=by rw[h] at hw;linear_combination hw
    exact_mod_cast hk
  · left
    have hk:((k:ℂ))=(1:ℂ):=by rw[h] at hw;linear_combination hw
    exact_mod_cast hk

end GeneralMultibrot.ActualNormalizedFilledEnd
