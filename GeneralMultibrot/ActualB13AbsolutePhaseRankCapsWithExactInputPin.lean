/- Coherent absolute phase rank caps. The two adjacent endpoints
are identified by injectivity on the *same* small petal lift,
not by the global folded projection or by a two-channel shortcut.
Uniform metric cost is inherited from the original B8 deck inputs.
Reconstructed unverified assembly. -/
module
public import GeneralMultibrot.ActualB13RankedCapInputPaths
public import GeneralMultibrot.ActualB13AuxiliaryCapFamilyLift
public import GeneralMultibrot.ActualB13ForwardDeckInPetalRing
public import GeneralMultibrot.ActualB13AbsolutePhaseRankForward
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_absolute_phase_rank_caps_with_exact_input_pin {d n i:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){α β H:ℝ}{Q W Kᵢ Yᵢ:Set ℂ}
    (R:RawRankCensus hd c n a α β H Q W)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    {p₀ P₀:ℂ→ℂ}{h₀:ℝ}(L:ActualLiftedEnd p₀ P₀ h₀)
    {F G:ℂ→ℂ}{zret:ℝ×ℝ→ℂ}{m C:ℝ}
    (A:RankedBandLeftCaps R L F G zret m C)
    (B:RankedPhysicalCaps R L F G zret m C A)
    (hαβ:α < β)
    (hzC:ContinuousOn zret (Icc α β×ˢIoo (0:ℝ) 1))
    (hzM:MapsTo zret (Icc α β×ˢIoo (0:ℝ) 1) 𝔻)
    (hz0:Tendsto (fun t:ℝ=>zret (α,t)) (𝓝[>]0) (𝓝 0))
    (hG:ContinuousOn G 𝔻)
    (Aᵢ:FilledEnd Yᵢ Kᵢ){b:ℂ}(Dᵢ:DiskCoordinates Aᵢ.D b)
    {pᵢ Pᵢ:ℂ→ℂ}{hᵢ:ℝ}{Y' Q' K':Set ℂ}(Mᵢ:BasedPetalMark Y' Q' K' pᵢ Pᵢ hᵢ)
    {J Iinv:ℂ→ℂ}(hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hI0:Iinv 0=0)
    (hBack:∀z∈𝔻,Iinv (J z)=G z)
    (hPhys:∀z∈𝔻,Aᵢ.Q (Dᵢ.φ (pᵢ (J z)))=(criticalIter d c)^[i] (F (G z)))
    (hDeck:∀k:ℤ,J (L.T' (L.T 0+k))∈(Mᵢ.L.T'∘Mᵢ.R.T) '' S Mᵢ.A.h)
    (hIinj:InjOn Iinv ((Mᵢ.L.T'∘Mᵢ.R.T) '' S Mᵢ.A.h))
    {g:ℂ→ℂ}{Wᵢ:Set ℂ}(hgW:g ''Wᵢ=Mᵢ.W)
    (hgP:∀z∈Wᵢ,Aᵢ.Q (Dᵢ.φ (g z))=z)
    (hgK:∀z∈Kᵢ,g z=Dᵢ.ψ (Aᵢ.H z))
    (hK:(criticalIter d c)^[i] ''range R.v⊆Kᵢ)
    (hNC:∀j:Fin d,j.val≠0→IsPreconnected (Kᵢ\{(criticalIter d c)^[i] (R.v j)}))
    {w:ℂ}(hw:w∈S h₀)(hwi:w.im=h₀/2)(hNear:dd 0 (L.T' w)≤C)(hm:0 < m)(hmh:m≤h₀):
    ∃S₀:RelativePhysicalCapFamily (c:=c) hd Aᵢ Dᵢ pᵢ ((d:ℝ)^i/(d:ℝ)^n) d,
      (∀j,S₀.U j=(d:ℝ)^i*R.Uall j∧S₀.V j=(d:ℝ)^i*R.Vall j)∧
      (∀j,S₀.x j=(criticalIter d c)^[i] (R.v j)∧S₀.y j=(criticalIter d c)^[i] (R.w j))∧
      S₀.u ⟨0,by omega⟩=0∧
      (∀j,dd 0 (S₀.u j)≤2*C+π*(d:ℝ)/m)∧
      (∀j,dd 0 (S₀.v j)≤2*C+π*((d+1:ℕ):ℝ)/m)∧
      (∀j,S₀.u j=J (L.T' (L.T 0+A.j j))):=by
  obtain ⟨η,hηc,hηm,hη0,hη1,hηG⟩:=actual_ranked_cap_input_paths hd R L A B hαβ hzC hzM hz0 hG
  let f:=criticalIter d c
  let s:ℝ:=(d:ℝ)^i/(d:ℝ)^n
  let z:=fun j:Fin d=>J (η j 0)
  let w':=fun j:Fin d=>J (η j 1)
  let γ:=fun j:Fin d=>J∘η j
  let U:=fun j:Fin d=>(d:ℝ)^i*R.Uall j
  let V:=fun j:Fin d=>(d:ℝ)^i*R.Vall j
  let x:=fun j:Fin d=>f^[i] (R.v j)
  let y:=fun j:Fin d=>f^[i] (R.w j)
  let Im:=(Mᵢ.L.T'∘Mᵢ.R.T) '' S Mᵢ.A.h
  have hzM:∀j,z j∈𝔻:=fun j=>hJm (hηm j ⟨le_rfl,zero_le_one⟩)
  have hwM:∀j,w' j∈𝔻:=fun j=>hJm (hηm j ⟨zero_le_one,le_rfl⟩)
  have hx:∀j,x j∈Kᵢ:=fun j=>hK (mem_image_of_mem _ (mem_range_self j))
  have hy:∀j,y j∈Kᵢ:=fun j=>by dsimp [y]; rw [hCyc]; exact hx _
  have hzIm:∀j,z j∈Im:=fun j=>by dsimp[z];rw[hη0];exact hDeck _
  have hwIm:∀j,w' j∈Im:=fun j=>by dsimp[w'];rw[hη1];exact hDeck _
  have hzF:∀j,Aᵢ.Q (Dᵢ.φ (pᵢ (z j)))=x j:=by
    intro j
    dsimp[z,x]
    rw[hPhys _ (hηm j ⟨le_rfl,zero_le_one⟩),hηG _ _ ⟨le_rfl,zero_le_one⟩,B.capStart,A.vPhysical]
  have hwF:∀j,Aᵢ.Q (Dᵢ.φ (pᵢ (w' j)))=y j:=by
    intro j
    dsimp[w',y]
    rw[hPhys _ (hηm j ⟨zero_le_one,le_rfl⟩),hηG _ _ ⟨zero_le_one,le_rfl⟩,B.capEnd,B.nextPhysical]
  obtain ⟨_,_,_,hMP,hM0,_⟩:=actual_based_petal_ring_lift_injective Mᵢ
  have hPin (v t:ℂ)(hv:v∈Im)(ht:t∈Kᵢ)(he:Aᵢ.Q (Dᵢ.φ (pᵢ v))=t):
      pᵢ v=Dᵢ.ψ (Aᵢ.H t):=by
    obtain ⟨r,hr,rfl⟩:=hv
    rw[hMP _ hr] at he ⊢
    have hqW : Mᵢ.A.P r ∈ g '' Wᵢ := by rw [hgW]; exact (Mᵢ.A.chart.af.maps hr).1
    obtain ⟨q,hq,hqr⟩:=hqW
    rw[←hqr,hgP _ hq] at he
    rw[←hqr,he,hgK _ ht]
  have hFirst:z ⟨0,by omega⟩=0:=by
    have h0I:(0:ℂ)∈Im:=⟨Mᵢ.a,Mᵢ.ma,hM0⟩
    apply hIinj (hzIm _) h0I
    dsimp[z]
    rw[hBack _ (hηm _ ⟨le_rfl,zero_le_one⟩),hηG _ _ ⟨le_rfl,zero_le_one⟩,B.capStart,hI0]
    exact tendsto_nhds_unique (by simpa only[R.first] using A.vLim ⟨0,by omega⟩) hz0
  have hAdj:∀j k:Fin d,j.val+1=k.val→y j=x k∧w' j=z k∧IsPreconnected (Kᵢ\{x k}):=by
    intro j k h
    have hlt:j.val+1 < d:=h ▸ k.isLt
    have he:rankSuccessor hd j=k:=Fin.ext (by change (j.val+1)%d=k.val;rw[Nat.mod_eq_of_lt hlt,h])
    have hEnd:B.nextTip j=A.v k:=by rw[B.nextExact,if_pos hlt,he]
    refine ⟨by dsimp[x,y];rw[hCyc,he],?_,hNC k (by omega)⟩
    apply hIinj (hwIm j) (hzIm k)
    dsimp[w',z]
    rw[hBack _ (hηm _ ⟨zero_le_one,le_rfl⟩),hBack _ (hηm _ ⟨le_rfl,zero_le_one⟩),
       hηG _ _ ⟨zero_le_one,le_rfl⟩,hηG _ _ ⟨le_rfl,zero_le_one⟩,B.capEnd,B.capStart,hEnd]
  have hCap:∀j,∀t∈Ioo (0:ℝ) 1,Aᵢ.Q (Dᵢ.φ (pᵢ (γ j t)))=
      physicalStrip hd c (s*actualRayLoopPotential t,actualRayLoopAngle (U j) (V j) t):=by
    intro j t ht
    dsimp[γ]
    rw[hPhys _ (hηm _ (Ioo_subset_Icc_self ht)),hηG _ _ (Ioo_subset_Icc_self ht),B.capPhysical _ _ ht,
      physicalStrip_iterate hd hc (div_pos (actualRayLoopPotential_mem ht).1 (by positivity)) i]
    congr 1
    apply Prod.ext
    · dsimp[s];ring
    · dsimp[U,V,actualRayLoopAngle];ring
  have hzn:∀j,dd 0 (z j)≤2*C+π*(d:ℝ)/m:=by
    intro j
    dsimp[z]
    rw[hη0]
    exact (actual_absolute_phase_rank_near hm hmh L hw hwi hNear hJd hJm hJ0
      (show |(A.j j:ℝ)|≤d from by rw[abs_le];exact_mod_cast And.intro (A.jBounds j).1 ((A.jBounds j).2.trans (Int.ofNat_nonneg d)))).2
  have hwn:∀j,dd 0 (w' j)≤2*C+π*((d+1:ℕ):ℝ)/m:=by
    intro j
    dsimp[w']
    rw[hη1]
    apply (actual_absolute_phase_rank_near hm hmh L hw hwi hNear hJd hJm hJ0 (d:=d+1) ?_).2
    rw[Int.cast_add]
    calc
      |(B.closing:ℝ)+A.j j|≤|(B.closing:ℝ)|+|(A.j j:ℝ)|:=abs_add_le _ _
      _≤1+d:=add_le_add B.closingBound (by rw[abs_le];exact_mod_cast And.intro (A.jBounds j).1 ((A.jBounds j).2.trans (Int.ofNat_nonneg d)))
      _=((d+1:ℕ):ℝ):=by push_cast;ring
  exact ⟨⟨U,V,x,y,z,w',γ,hx,hy,hzM,hwM,fun j=>hPin _ _ (hzIm j) (hx j) (hzF j),
     fun j=>hPin _ _ (hwIm j) (hy j) (hwF j),
     fun j=>GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i) hd hc (R.vLand j),
     fun j=>GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=i) hd hc (R.wLand j),
     fun j=>hJd.continuousOn.comp (hηc j) (hηm j),fun j=>hJm.comp (hηm j),
     fun _=>rfl,fun _=>rfl,hCap,hAdj⟩,fun _=>⟨rfl,rfl⟩,fun _=>⟨rfl,rfl⟩,hFirst,hzn,hwn,fun j=>congrArg J (hη0 j)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
