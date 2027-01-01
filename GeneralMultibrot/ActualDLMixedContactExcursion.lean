/- Actual DL5 mixed-contact version, including one ideal and one added physical endpoint. -/
module
public import GeneralMultibrot.ActualDLCompleteContactExcursion
public import GeneralMultibrot.ActualDLFreeSideExcursion

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000
theorem actual_mixed_free_side_excursion {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTc:IsCompact T)
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {k:ℝ}(hk:0<k){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S k))
    (Jm:MapsTo J (S k) (S A.h))(Ji:InjOn J (S k))
    (JImage:J '' S k=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S k, k - δ < z.im → r < (J z).im)
    {u v c a:ℝ}(hc:c∈Ioo u v)
    (hSlit:Tendsto J (𝓝[S k] (a:ℂ)) (𝓝 (c:ℂ)))
    (hFree:∀x∈Ioo u v,R.axisPhase x∉closure (A.theta '' (T\K)))
    (hRegions:∀z∈T\K,∃ B:PhysicalAttachment T K (U\K),z∈B.B)
    {g:ℝ→ℂ}(hgc:ContinuousOn g (Icc 0 1))(hgm:MapsTo g (Ioo 0 1) (S A.h))
    {x y:ℝ}(hx:x≤u)(hy:v≤y)
    (hg0:g 0=(x:ℂ)∨(g 0∈S A.h∧A.P (g 0)∈T\K∧
      g 0∈leftAttachmentRegions (T:=T) (K:=K) (Y:=U\K) R u))
    (hg1:g 1=(y:ℂ)∨(g 1∈S A.h∧A.P (g 1)∈T\K∧
      g 1∈rightAttachmentRegions (T:=T) (K:=K) (Y:=U\K) R v)):
    ∃s t:ℝ,0≤s∧s<t∧t≤1∧
      (∀r∈Ioo s t,g r∈J '' S k)∧
      ∃ x'≤u,∃ y'≥v,ContactWitness A.h k J x' (g s)∧ContactWitness A.h k J y' (g t):=by
  let Y:=U\K
  let P:=A.P
  let h:=A.h
  let W:=J '' S k
  have hh:0<h:=A.chart.af.h_pos
  have hY:IsOpen Y:=hU.sdiff hK.isClosed
  have hYK:Y⊆Kᶜ:=fun _ hz=>hz.2
  have huv:u<v:=hc.1.trans hc.2
  let L:=leftAttachmentRegions (T:=T) (K:=K) (Y:=Y) R u
  let M:=rightAttachmentRegions (T:=T) (K:=K) (Y:=Y) R v
  let Z₀:=S h∩P⁻¹'(T\K)
  obtain ⟨hLo,hMo,hCov,hDis⟩:=actual_free_side_attachment_partition A.exteriorPair hK hY hYK A.chart.af R A.fibers hRegions huv hFree
  have hXc:x<c:=hx.trans_lt hc.1
  have hYc:c<y:=hc.2.trans_le hy
  obtain ⟨εx,hεx,hxSt⟩:=actual_ideal_contact_stability hh hk Jd Jm Ji hTop hSlit hXc.ne
  obtain ⟨εy,hεy,hySt⟩:=actual_ideal_contact_stability hh hk Jd Jm Ji hTop hSlit hYc.ne'
  let e:=min εx (dist (x:ℂ) (y:ℂ)/2)
  let f:=min εy (dist (x:ℂ) (y:ℂ)/2)
  have hdist:0<dist (x:ℂ) (y:ℂ):=dist_pos.mpr (fun h=>(hXc.trans hYc).ne (ofReal_injective h))
  have hepos:0<e:=lt_min hεx (half_pos hdist)
  have hfpos:0<f:=lt_min hεy (half_pos hdist)
  have hxB:(x:ℂ)∉ball (y:ℂ) f:=by
    intro hx
    have he':dist (x:ℂ) (y:ℂ)<f:=mem_ball.mp hx
    dsimp [f] at he'
    linarith [min_le_right εy (dist (x:ℂ) (y:ℂ)/2)]
  have hyB:(y:ℂ)∉ball (x:ℂ) e:=by
    intro hy
    have he':dist (y:ℂ) (x:ℂ)<e:=mem_ball.mp hy
    rw [dist_comm] at he'
    dsimp [e] at he'
    linarith [min_le_right εx (dist (x:ℂ) (y:ℂ)/2)]
  have hLR:∀z∈Z₀,z∈ball (x:ℂ) e→z∉M:=by
    intro z hz hzB hzM
    obtain ⟨D,hD⟩:=mem_iUnion.mp hzM
    obtain ⟨C,hCc,hCp,hmC,hzC,hC⟩:=actual_added_contact_witness A R hTc JImage D.1 hD hz.2
    exact hxSt hCc hCp hmC hzC (mem_ball.mpr ((mem_ball.mp hzB).trans_le (min_le_left _ _))) hC
      (Or.inl ⟨hXc,hc.2.trans_le D.2⟩)
  have hRL:∀z∈Z₀,z∈ball (y:ℂ) f→z∉L:=by
    intro z hz hzB hzL
    obtain ⟨D,hD⟩:=mem_iUnion.mp hzL
    obtain ⟨C,hCc,hCp,hmC,hzC,hC⟩:=actual_added_contact_witness A R hTc JImage D.1 hD hz.2
    exact hySt hCc hCp hmC hzC (mem_ball.mpr ((mem_ball.mp hzB).trans_le (min_le_left _ _))) hC
      (Or.inr ⟨D.2.trans_lt hc.1,hYc⟩)
  have hLstrip:L⊆S h:=by
    intro z hz
    obtain ⟨D,hDz⟩:=mem_iUnion.mp hz
    rcases hDz with ⟨w,hw,rfl⟩
    exact D.1.maps hw
  have hMstrip:M⊆S h:=by
    intro z hz
    obtain ⟨D,hDz⟩:=mem_iUnion.mp hz
    rcases hDz with ⟨w,hw,rfl⟩
    exact D.1.maps hw
  let X:=S h∪({(x:ℂ),(y:ℂ)}:Set ℂ)
  let Z:=X\W
  let L':=L∪ball (x:ℂ) e
  let M':=M∪ball (y:ℂ) f
  have hWo:IsOpen W:=by
    change IsOpen (J '' S k)
    rw [JImage]
    exact A.chart.af.diff.continuousOn.isOpen_inter_preimage (isOpen_S _) hTc.isClosed.isOpen_compl
  have hZc:IsClosed ((Subtype.val:X→ℂ)⁻¹'Z):=by
    have he:(Subtype.val:X→ℂ)⁻¹'Z=(Subtype.val:X→ℂ)⁻¹'Wᶜ:=by
      ext z;exact ⟨fun hz=>hz.2,fun hz=>⟨z.2,hz⟩⟩
    rw [he];exact hWo.isClosed_compl.preimage continuous_subtype_val
  have hZZ:∀z∈Z,z∈S h→z∈Z₀:=by
    intro z hz hzS
    refine ⟨hzS,?_ ,(A.chart.af.maps hzS).2⟩
    by_contra hn
    apply hz.2
    change z∈J '' S k
    rw [JImage]
    exact ⟨hzS,hn⟩
  have hZxy:∀z∈Z,z∉S h→z=(x:ℂ)∨z=(y:ℂ):=fun z hz hn=>by
    rcases hz.1.resolve_left hn with h|h
    · exact Or.inl h
    · exact Or.inr h
  have hZCov:Z⊆L'∪M':=by
    intro z hz
    by_cases h:z∈S h
    · rcases hCov (hZZ z hz h) with he|he
      · exact Or.inl (Or.inl he)
      · exact Or.inr (Or.inl he)
    · rcases hZxy z hz h with rfl|rfl
      · exact Or.inl (Or.inr (mem_ball_self hepos))
      · exact Or.inr (Or.inr (mem_ball_self hfpos))
  have hZDis:∀z∈Z,z∈L'→z∈M'→False:=by
    intro z hz hL hM
    by_cases h:z∈S h
    · have hz₀:=hZZ z hz h
      rcases hL with hL|hL
      · rcases hM with hM|hM
        · exact hDis z hz₀ hL hM
        · exact hRL z hz₀ hM hL
      · rcases hM with hM|hM
        · exact hLR z hz₀ hL hM
        · rcases hCov hz₀ with hzL|hzM
          · exact hRL z hz₀ hM hzL
          · exact hLR z hz₀ hL hzM
    · rcases hZxy z hz h with rfl|rfl
      · rcases hM with hM|hM
        · exact h (hMstrip hM)
        · exact hxB hM
      · rcases hL with hL|hL
        · exact h (hLstrip hL)
        · exact hyB hL
  have hxZ:(x:ℂ)∈Z:=⟨Or.inr (Or.inl rfl),fun hxW=>by
    change (x:ℂ)∈J '' S k at hxW
    rw [JImage] at hxW
    simpa [S] using hxW.1.1⟩
  have hyZ:(y:ℂ)∈Z:=⟨Or.inr (Or.inr rfl),fun hyW=>by
    change (y:ℂ)∈J '' S k at hyW
    rw [JImage] at hyW
    simpa [S] using hyW.1.1⟩
  have hStart:g 0∈Z∩L':=by
    rcases hg0 with he|⟨hS,hT,hL⟩
    · rw [he];exact ⟨hxZ,Or.inr (mem_ball_self hepos)⟩
    · refine ⟨⟨Or.inl hS,?_⟩,Or.inl hL⟩
      change g 0∉J '' S k
      rw [JImage]
      exact fun h=>h.2 hT.1
  have hFinish:g 1∈Z∩M':=by
    rcases hg1 with he|⟨hS,hT,hM⟩
    · rw [he];exact ⟨hyZ,Or.inr (mem_ball_self hfpos)⟩
    · refine ⟨⟨Or.inl hS,?_⟩,Or.inl hM⟩
      change g 1∉J '' S k
      rw [JImage]
      exact fun h=>h.2 hT.1
  have hgm':MapsTo g (Icc 0 1) X:=by
    intro t ht
    by_cases h:t=0
    · rw [h];exact hStart.1.1
    by_cases he:t=1
    · rw [he];exact hFinish.1.1
    exact Or.inl (hgm ⟨lt_of_le_of_ne ht.1 (Ne.symm h),lt_of_le_of_ne ht.2 he⟩)
  obtain ⟨s,t,hs,hst,ht,hNo,hLs,hRt⟩:=actual_closed_side_excursion_on_obstacle
    (X:=X) (A:=L') (B:=M') (Z:=Z) (show (0:ℝ)<1 by norm_num)
    (hLo.union isOpen_ball) (hMo.union isOpen_ball) hZDis hZCov hZc hgc hgm'
    hStart hFinish
  refine ⟨s,t,hs,hst,ht,?_ ,?_⟩
  · intro r hr
    by_contra hn
    exact hNo r hr ⟨hgm' ⟨hs.trans hr.1.le,hr.2.le.trans ht⟩,hn⟩
  have left:∃ x' ≤ u,ContactWitness h k J x' (g s):=by
    by_cases hS:g s∈S h
    · have hz:=hZZ _ hLs.1 hS
      have hL:g s∈L:=by
        rcases hCov hz with hL|hM
        · exact hL
        · exact False.elim (hZDis _ hLs.1 hLs.2 (Or.inl hM))
      obtain ⟨D,hD⟩:=mem_iUnion.mp hL
      exact ⟨D.1.mark,D.2,actual_added_contact_witness A R hTc JImage D.1 hD hz.2⟩
    · rcases hZxy _ hLs.1 hS with he|he
      · refine ⟨x,hx,{(x:ℂ)},isCompact_singleton,isPreconnected_singleton,by simp,by simp [he],?_⟩
        intro z hz;exact Or.inl hz
      · exact False.elim (hZDis _ hLs.1 hLs.2 (Or.inr (he.symm ▸ mem_ball_self hfpos)))
  have right:∃ y' ≥ v,ContactWitness h k J y' (g t):=by
    by_cases hS:g t∈S h
    · have hz:=hZZ _ hRt.1 hS
      have hM:g t∈M:=by
        rcases hCov hz with hL|hM
        · exact False.elim (hZDis _ hRt.1 (Or.inl hL) hRt.2)
        · exact hM
      obtain ⟨D,hD⟩:=mem_iUnion.mp hM
      exact ⟨D.1.mark,D.2,actual_added_contact_witness A R hTc JImage D.1 hD hz.2⟩
    · rcases hZxy _ hRt.1 hS with he|he
      · exact False.elim (hZDis _ hRt.1 (Or.inr (he.symm ▸ mem_ball_self hepos)) hRt.2)
      · refine ⟨y,hy,{(y:ℂ)},isCompact_singleton,isPreconnected_singleton,by simp,by simp [he],?_⟩
        intro z hz;exact Or.inl hz
  obtain ⟨x',hx',hX⟩:=left
  obtain ⟨y',hy',hY⟩:=right
  exact ⟨x',hx',y',hy',hX,hY⟩


end GeneralMultibrot.ActualDLRealAttachment
