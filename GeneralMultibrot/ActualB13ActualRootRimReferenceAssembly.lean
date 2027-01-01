/-  Root of literal coarse Side: choose the native old root strip
from the actual registered anchor ray, construct its reference
arm OUTSIDE the whole unique root bush, clamp only that exterior
arm to the ordinary rim, and preserve its exact literal class at
every high start with the same root native disk completion. -/
module
public import GeneralMultibrot.ActualB13NativeOuterReferenceOutsideAllBushes
public import GeneralMultibrot.ActualB13MultiRootExteriorClampClasses
public import GeneralMultibrot.ActualB13LiteralCoarseNativeRefInduction
public import GeneralMultibrot.ActualB13LiteralRootRegistryInit
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5700000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_root_rim_reference_from_prescribed_native_many
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hK:0≤Kshift)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    {l:ℕ}{r Λ Rsize Csize δ ye r₀ Rχ:ℝ}
    (BC:ActualSideCombinatorics T.p l bound δ)
    (M:ActualSideMetrics hd c T.p l r Λ Rsize Csize δ)
    (hr:1<r)(hR:0<Rχ)(hye:0<ye)(hyeθ:ye<θ)
    (hYe:heightRadius ye=Rχ)(h0e:r₀≤heightRadius ye)
    {ARoot:ℝ}(hRoot:ARoot∈landingAngles d hd c (T.cell 1).y)
    (χ:Fin (T.p 0)→ℂ≃ₜℂ)(hχM:∀i,M.χ 0 i.val=χ i)
    (hχ:∀i z,z∉T.K 0 i → r₀≤‖T.θ 0 i z‖→χ i z=T.θ 0 i z/(Rχ:ℂ))
    (hOpen:∀i,{z:ℂ|‖χ i z‖<1}=roundInside (T.K 0 i) (T.θ 0 i) Rχ)
    {g₀ L:Fin (T.p 0)→ℂ→ℂ}
    (hG₀:∀i,OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P (V.W 0 i).A.h
      ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c (phaseDivider T 0 i) ((d:ℝ)^i.val*ARoot)) (g₀ i))
    (hL:∀i,MapsTo (L i) (S θ) (S ((V.W 0 i).A.h)))
    (hOld:∀i j,(Q 0 i).oldLift j=g₀ i ∘ L i):
    ∃Ω:ℕ→ℝ→ℂ,
      (∀i<T.p 0,FullPath ({z:ℂ|∀v<T.p 0,1≤‖M.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
        (actualSideStart hd c δ i) ((M.χ 0 i).symm 1) (Ω i))∧
      ∀k<T.p 1,Lnd (positivePostcritical d c)ᶜ
        (join (actualSideRecursiveOmega M Ω 0 k) (actualAccessNativeCompletion R hK Q ye 0 k))
        (actualLiteralRootInit T δ ARoot k):=by
  classical
  let K:=T.K 0
  let P:=positivePostcritical d c
  let O:=fun i:Fin (T.p 0)=>roundInside (K i) (T.θ 0 i) Rχ
  let a:=fun i:Fin (T.p 0)=>g₀ i (L i ((ye:ℂ)*I))
  have hyeS:((ye:ℂ)*I)∈S θ:=by simpa[S] using And.intro hye hyeθ
  have hP:P⊆⋃i,K i:=actual_positive_postcritical_in_flowers hd (T.p_pos 0) (q := T.q 0)
    (by have :=(T.qBound 0).1;omega) (T.L 1) (T.G 1)
  have hGeo(i:Fin (T.p 0)):=GeneralMultibrot.ActualPhaseAFlowerGrowth.actual_state_next_flowers hd (T.qBound 0).1 hc (T.yPeriod 0)
    (show (0:ℝ)<1 by norm_num) (T.L 0) (T.L 1) (T.G 0) (T.G 1)
    (T.cell 0) (T.cell 1) (T.nest 0) i
  have hKG:(⋃i,K i)⊆filledJuliaSet d c:=iUnion_subset (actual_tower_terminal_flower_subset_filled T 0)
  have hRχ:1<Rχ:=by rw[←hYe];exact Real.one_lt_exp_iff.2 (by positivity)
  have hD(i:Fin (T.p 0)):closure (O i)⊆{z:ℂ|‖χ i z‖≤1}:=by
    apply closure_minimal
    · exact fun z hz=>(show ‖χ i z‖ < 1 from (Set.ext_iff.mp (hOpen i) z).mpr hz).le
    · exact isClosed_le ((χ i).continuous.norm) continuous_const
  have hDis:Pairwise fun i j=>Disjoint (closure (O i)) (closure (O j)):=by
    intro i j hij
    refine disjoint_left.2 (fun z hi hj=>?_ )
    have e:=M.sib 0 i.val (by simpa using i.isLt) j.val (by simpa using j.isLt)
      (fun h=>hij (Fin.ext h)) z (by rw[hχM i];exact (hD i hi).trans_lt hr)
    rw[hχM j] at e
    exact hr.not_ge (e.trans (hD j hj))
  obtain ⟨Cl,hCl,hNot,hFix,hHomFix⟩:=GeneralMultibrot.ActualDLFiniteOldHoleClamp.actual_finite_old_hole_clamp_with_fixed_exterior
    (V:=univ) hP (fun i=>(hGeo i).1) (fun i=>(hGeo i).2.1)
    (fun i=>criticalOrbit d c (i.val+1))
    (fun i=>⟨actual_tower_prefix_point_mem_own_flower T 0 i,⟨i.val,rfl⟩⟩)
    (T.φ 0) (T.θ 0) (T.exterior 0) (fun _=>Rχ) (fun _=>hRχ)
    (fun _=>subset_univ _) hDis
  have hDOpen (j:Fin (T.p 0)) : Cl.D j = {z : ℂ | ‖χ j z‖ < 1} :=
    (congrFun hCl j).trans (hOpen j).symm
  have hAnchor(i:Fin (T.p 0)):(d:ℝ)^i.val*ARoot∈landingAngles d hd c (phaseDivider T 0 i):=
    GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands hd hc.1 hRoot
  have hHeight(k:ℕ):δ≤(d:ℝ)^k*δ:=by
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) BC.δpos.le
  have hPin(i:Fin (T.p 0))(u:Fin (T.q 0)):(Q 0 i).oldLift u ((ye:ℂ)*I)=a i:=by rw[hOld];rfl
  let u₀:Fin (T.q 0):=⟨0,by have :=(T.qBound 0).1;omega⟩
  have hRim(i:Fin (T.p 0)):(V.W 0 i).Φ (a i)=(χ i).symm 1:=by
    have h:=actual_native_old_rim_projection T 0 i (Q 0 i) (χ i) hR hye hyeθ h0e (hχ i) u₀ 0
    simp only[Int.cast_zero,add_zero,hPin,hΦ,hYe,div_self (Complex.ofReal_ne_zero.2 hR.ne')] at h
    exact h
  have hRawExists(i:Fin (T.p 0)):
      ∃raw,FullPath (Pᶜ∩(⋃j,K j)ᶜ) (actualSideStart hd c δ i.val) ((χ i).symm 1) raw∧
        Lnd Pᶜ (join raw ((V.W 0 i).Φ∘actualNativeBlockTail (a i)))
          (highPhysicalArm hd c (phaseDivider T 0 i) ((d:ℝ)^i.val*δ) 0 ((d:ℝ)^i.val*ARoot)):=by
    let W:=V.W 0 i
    have hz:L i ((ye:ℂ)*I)∈S W.A.h:=hL i hyeS
    have hRing:∀u∈S W.A.h,W.A.Q (W.D.φ (W.p (g₀ i u)))∉⋃j,K j:=by
      intro u hu
      rw[(hG₀ i).proj u hu,W.hProj u (by rwa[W.hR])]
      exact (W.A.U.af.maps hu).2
    obtain ⟨raw,hRawPos,hRawAll,hRawClass⟩:=
      actual_native_outer_reference_arm_outside_all_bushes hd hc.1 W.A W.D (hGeo i).2.2.1 hKG
        (hAnchor i) (hG₀ i) (W.cover.maps.mono_right sdiff_subset) W.cover.diff.continuousOn
        (actual_B8_projection_avoids_full_positive_orbit hc W)
        (actual_retained_b8_projection_continuous_and_base V 0 i).2 hRing
        (A₀:=0) (BC.δpos.trans_le (hHeight i.val)) hz
    refine ⟨raw,?_,hRawClass _ (actual_native_block_tail_full ((hG₀ i).maps hz))⟩
    refine ⟨hRawPos.1,fun t ht=>⟨hRawPos.2.1 ht,hRawAll.2.1 ht⟩,hRawPos.2.2.1,?_⟩
    exact hRawPos.2.2.2.trans (hRim i)
  choose raw hRaw hClass using hRawExists
  have hStart(i j:Fin (T.p 0)):actualSideStart hd c δ i.val∉Cl.D j:=by
    intro hz
    have hj:‖χ j (actualSideStart hd c δ i.val)‖<1:=(Set.ext_iff.mp (hDOpen j) _).mp hz
    have hh:‖M.χ 0 j.val (actualSideStart hd c δ i.val)‖<r:=by
      rw[hχM j]; exact (show ‖χ j (actualSideStart hd c δ i.val)‖<1 from hj).trans hr
    have hb:=M.root j.val j.isLt _ hh
    rw[actualSideStart,directPhysicalStrip_green hd hc.1 (BC.δpos.trans_le (hHeight i.val))] at hb
    exact hb.not_ge (hHeight i.val)
  have hEnd(i j:Fin (T.p 0)):(χ i).symm 1∉Cl.D j:=by
    intro hz
    have hj:‖χ j ((χ i).symm 1)‖<1:=(Set.ext_iff.mp (hDOpen j) _).mp hz
    by_cases he:i=j
    · subst j;simpa using hj
    · have h:=M.sib 0 i.val (by simpa using i.isLt) j.val (by simpa using j.isLt)
        (fun h=>he (Fin.ext h)) ((χ i).symm 1) (by rw[hχM i];simpa using hr)
      rw[hχM j] at h
      exact hr.not_ge (h.trans hj.le)
  have hClRaw(i:Fin (T.p 0)):FullPath ((univ:Set ℂ)\⋃j,K j)
      (actualSideStart hd c δ i.val) ((χ i).symm 1) (raw i):=
    (hRaw i).mono (fun z hz=>⟨trivial,hz.2⟩)
  have hClPath(i:Fin (T.p 0)):=actual_multi_root_clamp_full_path Cl hP hNot hFix hHomFix
    (hClRaw i) (hStart i) (hEnd i)
  let Ω(k:ℕ):ℝ→ℂ:=Cl.r∘raw ⟨k%T.p 0,Nat.mod_lt _ BC.root⟩
  refine ⟨Ω,?_,?_⟩
  · intro k hk
    let i:Fin (T.p 0):=⟨k,hk⟩
    have hi:⟨k%T.p 0,Nat.mod_lt _ BC.root⟩=i:=Fin.ext (Nat.mod_eq_of_lt hk)
    have h:= (hClPath i).1.mono (fun z hz=>show z∈{w:ℂ|∀v<T.p 0,1≤‖M.χ 0 v w‖}∩Pᶜ from
      ⟨fun v hv=>by
        let j:Fin (T.p 0):=⟨v,hv⟩
        rw[hχM j]
        apply le_of_not_gt
        intro hb
        exact hz.2 (mem_iUnion.2 ⟨j,(Set.ext_iff.mp (hDOpen j) _).mpr hb⟩),
      fun hb=>by obtain ⟨j,hj⟩:=mem_iUnion.1 (hP hb);exact hz.2 (mem_iUnion.2 ⟨j,Cl.KD j hj⟩)⟩)
    rw [← hχM i] at h
    simpa only[Ω,hi] using! h
  · intro k hk
    let i:=actualTowerIndex T 0 k
    let tail:=actualNativeBlockTail (a i)
    have hTail:=actual_native_block_tail_full ((hG₀ i).maps (hL i hyeS))
    have hTailPhys:=hTail.compOn (actual_retained_b8_projection_continuous_and_base V 0 i).1
      (actual_B8_projection_avoids_full_positive_orbit hc (V.W 0 i))
    have hComp:actualAccessNativeCompletion R hK Q ye 0 k=(V.W 0 i).Φ∘tail:=by
      simp only[actualAccessNativeCompletion,i,actualNativeDeparture,Int.cast_zero,add_zero,hPin,hΦ,tail]
    have hRaw' := (hRaw i).mono inter_subset_left
    have hFixClass:Lnd Pᶜ (Cl.r∘raw i) (raw i):=
      ((hClPath i).2.mono (show (univ:Set ℂ) \ (⋃j,K j) ⊆ Pᶜ from fun z hz h=>hz.2 (hP h))).symm
    have hLnd:=hFixClass.cat hTailPhys.refl_class
      (by rw[(hClPath i).1.2.2.2,hTailPhys.2.2.1,hRim])
    have hLow:=hLnd.trans (hClass i)
    have hHi:FullPath Pᶜ (actualSideStart hd c δ k) (actualSideStart hd c δ i.val)
      (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^i.val*δ)):=
      (actual_high_join_path hd hc.1 BC.δpos (hHeight k) (hHeight i.val)).mono inter_subset_right
    have hTailLand := hTailPhys.asLanded
    rw [show (V.W 0 i).Φ (g₀ i (L i ((ye:ℂ)*I))) = (χ i).symm 1 from hRim i] at hTailLand
    have hΩi : Ω (k%T.p 0) = Cl.r ∘ raw i := by
      dsimp only [Ω]
      rw [show (⟨k%T.p 0%T.p 0,Nat.mod_lt _ BC.root⟩ : Fin (T.p 0)) = i from Fin.ext (Nat.mod_mod _ _)]
    rw[hComp,actualSideRecursiveOmega,hΩi]
    exact (actual_landed_concat_assoc hHi ((hClPath i).1.mono (V := Pᶜ) (fun z hz h=>by
      obtain ⟨j,hj⟩:=mem_iUnion.1 (hP h);exact hz.2 (mem_iUnion.2 ⟨j,Cl.KD j hj⟩))) hTailLand).trans
      ((hHi.refl_class.cat hLow (hHi.2.2.2.trans (join_zero _ _ |>.trans (hClPath i).1.2.2.1).symm)).trans
        (actual_high_arm_base_change hd hc.1 (BC.δpos.trans_le (hHeight i.val)) (BC.δpos.trans_le (hHeight k)) (hAnchor i)))

end GeneralMultibrot.ActualNormalizedFilledEnd
