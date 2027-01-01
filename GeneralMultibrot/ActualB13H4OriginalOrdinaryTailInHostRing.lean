/-  An actual old marked universal strip has its ENTIRE sufficiently
low strip inside the chosen degree-one host-ring lift. This is a
genuine physical compact-end argument, not a guess of integer deck.
It initializes the prefix/suffix contact propagation even when the
first or last essential gap reaches the original endpoint. -/
module
public import GeneralMultibrot.ActualDLH4ActualCanonicalTargetStarHostSections
public import GeneralMultibrot.ActualNestedEndUniformLow
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualDLNestedRingLift
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_H4_original_low_in_host_ring
    {Y U K:Set ℂ}{P:ℂ→ℂ}{h:ℝ}(A:AF Y (𝓝ˢ K) P h)
    (B:RingCoordinates U K)(hKU:K⊆U)(hU:IsOpen U)(hYK:Y⊆Kᶜ)
    (T:EndTransport B.P P id B.h h):
    ∃η>0,∀z∈S h,z.im<η→z∈T.T '' S B.h:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  obtain ⟨δ,hδ,hLow⟩:=GeneralMultibrot.ActualNormalizedFilledEnd.actual_end_transport_uniform_low T ε hε
  obtain ⟨O,hO,hOnto⟩:=B.chart.onto δ hδ
  have hN:O∩U∈𝓝ˢ K:=inter_mem hO (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨η,hη,hP⟩:=A.low (O∩U) hN
  refine ⟨min η ε,lt_min hη hε,fun z hz hzi=>?_⟩
  have hZ:=hP z hz (hzi.trans_le (min_le_left _ _))
  have hW:P z∈U\K:=⟨hZ.2,hYK (A.maps hz)⟩
  obtain ⟨u,hu,huP⟩:=hOnto ⟨hZ.1,hW⟩
  have huS:u∈S B.h:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
  have hEq:P (T.T u)=P z:=by rw[T.c _ huS];exact huP
  obtain ⟨n,hn⟩:=hInj _ (T.m huS) z hz (hLow _ huS (hu.2.trans_le (min_le_left _ _)))
    (hzi.trans_le (min_le_right _ _)) hEq
  exact ⟨u+n,CanonicalIdeal.add_mem huS n,
    (actual_nested_lift_period_int T.per u huS n).trans hn.symm⟩

/-- Original proper near/far vertical coordinates really enter the
fixed host collar component, and their completed endpoints lie in
its closure. These are the starting data for the actual skipped
gap propagation. -/
theorem actual_H4_original_vertical_host_start
    {h:ℝ}{L:ℂ→ℂ}{r:ℝ}
    (hLow:∃η>0,∀z∈S h,z.im<η→z∈L '' S r)
    (χ:C(I,ℂ))(hχ:∀z∈Ioo (0:I) 1,χ z∈S h)
    (h0:(χ 0).im=0):
    χ 0∈closure (L '' S r)∧∃δ:I,0<δ∧∀t∈Ioo (0:I) δ,χ t∈L '' S r:=by
  obtain ⟨η,hη,hL⟩:=hLow
  have hA:∀ᶠ t in 𝓝[>] (0:I),(χ t).im<η:=
    (((continuous_im.comp χ.continuous).tendsto (0:I)).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show (χ 0).im < η by rw [h0]; exact hη))
  have hA':∀ᶠ t in 𝓝[>] (0:I),χ t∈L '' S r:=by
    filter_upwards[hA,Ioo_mem_nhdsGT (show (0:I)<1 from zero_lt_one)] with t ht hm
    exact hL _ (hχ _ hm) ht
  haveI : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  refine ⟨mem_closure_of_tendsto ((χ.continuous.tendsto (0:I)).mono_left nhdsWithin_le_nhds) hA',?_⟩
  obtain ⟨δ,hδ,hP⟩:=(nhdsGT_basis_of_exists_gt ⟨(1:I),zero_lt_one⟩).mem_iff.mp hA'
  exact ⟨δ,hδ,fun t ht=>hP ht⟩

theorem actual_H4_original_vertical_host_finish
    {h:ℝ}{L:ℂ→ℂ}{r:ℝ}
    (hLow:∃η>0,∀z∈S h,z.im<η→z∈L '' S r)
    (χ:C(I,ℂ))(hχ:∀z∈Ioo (0:I) 1,χ z∈S h)
    (h1:(χ 1).im=0):
    χ 1∈closure (L '' S r)∧∃δ:I,δ<1∧∀t∈Ioo δ (1:I),χ t∈L '' S r:=by
  obtain ⟨η,hη,hL⟩:=hLow
  have hB:∀ᶠ t in 𝓝[<] (1:I),(χ t).im<η:=
    (((continuous_im.comp χ.continuous).tendsto (1:I)).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show (χ 1).im < η by rw [h1]; exact hη))
  have hB':∀ᶠ t in 𝓝[<] (1:I),χ t∈L '' S r:=by
    filter_upwards[hB,Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one)] with t ht hm
    exact hL _ (hχ _ hm) ht
  haveI : (𝓝[<] (1:I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  refine ⟨mem_closure_of_tendsto ((χ.continuous.tendsto (1:I)).mono_left nhdsWithin_le_nhds) hB',?_⟩
  obtain ⟨δ,hδ,hP⟩:=(nhdsLT_basis_of_exists_lt ⟨(0:I),zero_lt_one⟩).mem_iff.mp hB'
  exact ⟨δ,hδ,fun t ht=>hP ht⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
