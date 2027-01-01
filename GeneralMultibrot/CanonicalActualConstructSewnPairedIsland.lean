/-
Private general-degree Multibrot AL4.3/5.1.3. Construct the
entire actual sewn fine-island paired mark system from the true
physical filled chart, actual complete finite target ray portrait
and actual companion geometry. The nonproper physical projection
is used globally only as a map into a one-hole bounded plane
exterior. Its local injectivity in the genuine cap gives exact
degree-one real mark transport, with no global inverse asserted.
-/
module
public import GeneralMultibrot.CanonicalActualSewnFiniteGaps
public import GeneralMultibrot.CanonicalActualFiniteGapFromRays
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.ActualLocalInnerEndTransport

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualLocalInnerEndTransport
open GeneralMultibrot.CanonicalActualSewnFiniteGaps
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.PrimitiveHullInversion
noncomputable section
namespace GeneralMultibrot.CanonicalActualConstructSewnPairedIsland
set_option maxHeartbeats 2400000

/-- The actual physical projection of an arbitrary genuine
sewn filled complement into a large single-hole physical
exterior carries the low ideal boundary with degree one. -/
theorem actual_sewn_to_physical_one_hole {Y₀ K₀ K X:Set ℂ}
    (A:FilledEnd Y₀ K₀)(hYb:IsBounded Y₀)(hYavoid:Y₀⊆K₀ᶜ)(hK₀:IsCompact K₀)
    (hKsub:K⊆K₀)(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hX:X⊆A.D\A.H '' K)
    {θ Q:ℂ→ℂ}{k:ℝ}(U:UniversalEnd X (𝓝ˢ (A.H '' K)) θ Q k):
    ∃(Y:Set ℂ)(φ θ' P:ℂ→ℂ)(h:ℝ)
      (E:ExteriorPair K φ θ')(V:UniversalEnd Y (𝓝ˢ K) θ' P h)
      (_R:ReflectedOrdinaryEnd θ' P h)(_T:EndTransport Q P A.Q k h),
      Y⊆Kᶜ:=by
  have hCap:A.H '' K⊆A.C:=by rw [←A.HC];exact image_mono hKsub
  have hKD:(A.H '' K)⊆A.D:=hCap.trans A.CD
  have hQK:∀z∈K₀,A.Q (A.H z)=z:=fun z hz=>A.QH (A.KV hz)
  have hBound:A.Q '' A.D⊆Y₀∪K₀:=by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hC:z∈A.C
    · exact Or.inr (A.Qcap.mapsTo hC)
    · exact Or.inl (A.exterior ⟨hz,hC⟩)
  obtain ⟨r,hr⟩:=((hYb.union hK₀.isBounded).subset hBound).subset_closedBall (0:ℂ)
  let B:=ball (0:ℂ) (max r 0+1)
  have hBpos:0<max r 0+1:=by linarith [le_max_right r 0]
  have hBsub:A.Q '' A.D⊆B:=fun z hz=>by
    apply mem_ball.mpr
    have e:=mem_closedBall.mp (hr hz)
    linarith [le_max_left r 0]
  have hKB:K⊆B:=by
    intro z hz
    apply hBsub
    exact ⟨A.H z,hKD (mem_image_of_mem _ hz),hQK z (hKsub hz)⟩
  let Y:=B\K
  have hYoutside:Y⊆Kᶜ:=fun z hz=>hz.2
  have hJm:MapsTo A.Q X Y:=by
    intro z hz
    have hZ:=hX hz
    refine ⟨hBsub ⟨z,hZ.1,rfl⟩,?_⟩
    by_cases hC:z∈A.C
    · obtain ⟨w,hw,rfl⟩:z∈A.H '' K₀:=A.HC.symm ▸ hC
      rw [hQK _ hw]
      exact fun h=>hZ.2 (mem_image_of_mem _ h)
    · exact fun h=>hYavoid (A.exterior ⟨hZ.1,hC⟩) (hKsub h)
  obtain ⟨φ,θ',E⟩:=exterior_pair_exists hK hKc hKf hKn
  obtain ⟨P,h,V,_,⟨R⟩⟩:=actual_one_hole_universal_end E hK hKn.nonempty isOpen_ball
    ((convex_ball (0:ℂ) _).isSimplyConnected ⟨0,mem_ball_self hBpos⟩) isBounded_ball hKB
  have hJphys:MapsTo A.Q (A.H '' K) K:=by
    rintro _ ⟨z,hz,rfl⟩;rw [hQK z (hKsub hz)];exact hz
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen (hX.trans sdiff_subset) hKD A.Qdiff.continuousOn hJphys U.af
  have hO: A.H '' A.V∈𝓝ˢ (A.H '' K):=(A.H.isOpenMap _ A.Vjordan.isOpen).mem_nhdsSet.mpr (image_mono (hKsub.trans A.KV))
  obtain ⟨τ,hτ,hLow⟩:=U.af.low (A.H '' A.V) hO
  have hJinj:InjOn A.Q (A.H '' A.V):=by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    have hz':A.Q (A.H z)=z:=A.QH hz
    have hw':A.Q (A.H w)=w:=A.QH hw
    rw [hz',hw'] at he
    exact congrArg A.H he
  have hJlow:InjOn A.Q (Q '' S (min τ k)):=hJinj.mono (by
    rintro z ⟨w,hw,rfl⟩
    exact hLow w ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩ (hw.2.trans_le (min_le_left _ _)))
  obtain ⟨T⟩:=actual_inner_end_transport_from_local_injectivity U V
    (A.Qdiff.mono (hX.trans sdiff_subset)) hJm hEnd ⟨_,lt_min hτ U.af.h_pos,hJlow⟩
  exact ⟨Y,φ,θ',P,h,E,V,R,T,hYoutside⟩

/-- Genuine complete actual sewn pair system and sorted mark
list. Its size is at most the actual number of physical rays,
not the number of all preimages of those rays in the original
global-period plane. All its cusp vertices are the prescribed
actual physical marks. -/
theorem actual_construct_sewn_paired_island {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y₀ K₀ K M X:Set ℂ}(A:FilledEnd Y₀ K₀)
    (hYb:IsBounded Y₀)(hYavoid:Y₀⊆K₀ᶜ)(hK₀:IsCompact K₀)
    (hKsub:K⊆K₀)(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKF:K⊆filledJuliaSet d c)(hMK:M⊆K)(hX:X⊆A.D\A.H '' K)
    {θ Q:ℂ→ℂ}{k:ℝ}(U:UniversalEnd X (𝓝ˢ (A.H '' K)) θ Q k)
    (hRay:(actualRayLandingPairs hd c M).Finite)(hRayN:(actualRayLandingPairs hd c M).Nonempty)
    (hComp:∀ v∈actualRayLandingPairs hd c M,∃ a b:ℝ,
      a<b∧b<a+1∧(v.1=stripExp (0,a)∨v.1=stripExp (0,b))∧
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 v.2)∧
      (K∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(b+a+1)/2))).Nonempty):
    ∃m:ℕ,∃r':ℕ→ℝ,∃G:SewnPairedIsland hd c (A.H '' K) Q k m r',
      0<m∧m≤(actualRayLandingPairs hd c M).ncard∧
      (∀i<m,r' i<r' (i+1))∧r' m=r' 0+1∧
      G.K=K∧G.H=A.H∧G.J=A.Q∧
      (∀x:ℝ,x∈actualRealRayMarks hd c M G.R↔G.R.axisPhase x∈G.C)∧
      (∀j:Fin G.pairs.m,G.H (G.pairs.pair j).p∈A.H '' M):=by
  classical
  obtain ⟨Y,φ,θ',P,h,E,V,R,T,hY⟩:=actual_sewn_to_physical_one_hole A hYb hYavoid hK₀ hKsub hK hKc hKf hKn hX U
  obtain ⟨C,hC,hCN,hNorm,hMark,Pairs,hPM⟩:=actual_construct_complete_paired_system hd hc E hK hKF hMK R hRay hRayN hComp
  obtain ⟨C',hC',hCN',hNorm',hCount,hMark'⟩:=actual_finite_ordinary_ray_mark_circle hd hc E hK hKF hMK R hRay hRayN
  have hCE:C=C':=by
    ext x;constructor
    · intro hx
      obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere (hNorm x hx)
      rw [←ha]
      exact (hMark' a).mp ((hMark a).mpr (by rw [ha];exact hx))
    · intro hx
      obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere (hNorm' x hx)
      rw [←ha]
      exact (hMark a).mp ((hMark' a).mpr (by rw [ha];exact hx))
  obtain ⟨m,hm,hmpos,r,hlt,hper,hCover,hSide⟩:=actual_sorted_real_marks hd R hC hCN hNorm hMark
  have hCov(x:ℝ):R.axisPhase x∈C↔∃j:Fin m,∃n:ℤ,x=r j+n:=(hMark x).symm.trans (hCover x)
  have hSide'(x:ℝ)(hx:R.axisPhase x∉C):=hSide x (fun he=>hx ((hMark x).mp he))
  let r':ℕ→ℝ:=fun j=>Classical.choose (T.ks (r j))
  have hMarks(j:ℕ):T.k (r' j)=r j:=Classical.choose_spec (T.ks (r j))
  have hlt'(j:ℕ)(hj:j<m):r' j<r' (j+1):=T.km.lt_iff_lt.mp (by rw [hMarks,hMarks];exact hlt j hj)
  have hper':r' m=r' 0+1:=T.km.injective (by rw [hMarks,T.kp,hMarks,hper])
  let O:=A.H '' A.V
  have hOo:IsOpen O:=A.H.isOpenMap _ A.Vjordan.isOpen
  have hKO:A.H '' K⊆O:=image_mono (hKsub.trans A.KV)
  have hJ:∀z∈O,A.Q z=A.H.symm z:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [A.H.symm_apply_apply]
    exact A.QH hz
  let G:SewnPairedIsland hd c (A.H '' K) Q k m r':=
    ⟨K,Y,φ,θ',P,A.Q,h,E,hK,hKF,hY,V,R,T,A.H,rfl,O,hOo,hKO,hJ,C,hC,Pairs,r,
      hCov,hSide',actual_sorted_next_is_mark R r hper hCov,hMarks⟩
  exact ⟨m,r',G,hmpos,by rw [hm,hCE];exact hCount,hlt',hper',rfl,rfl,rfl,hMark,
    fun j=>mem_image_of_mem _ (hPM j)⟩

end GeneralMultibrot.CanonicalActualConstructSewnPairedIsland
