/- End-to-end nonuniform PcEx marked geometric class assembly.
One actual calibrated global comparison F is corrected on
the genuine local charts, then moved by a relative marked
isotopy. An exterior reference is extended far enough for
the WHOLE isotopy. The actual common outer and individual
terminal peripheral classes are cancelled by ONE global QC
twist. The result respects all marked piece path classes. -/
module
public import GeneralMultibrot.ActualB14PcExPhysicalTwistFamily
public import GeneralMultibrot.ActualB14PcExCommonOuterPeripheral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualAKLSPolynomialQCLift
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 5000000

def PcExRadial {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(i:ι)(t:ℝ):ℂ:=
  (P.B i).symm ((1-t:ℝ):ℂ)
def PcExMark {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(i:ι):ℂ:=(P.B i).symm 0

theorem actual_PcEx_radial_landed {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(i:ι):
    LandedPath (PcExActualPeripheral P (some i)) (PcExRim P (some i)) (PcExMark P i) (PcExRadial P i):=by
  refine ⟨(P.B i).symm.continuous.continuousOn.comp (by fun_prop) (mapsTo_univ _ _),?_,?_,?_⟩
  · intro t ht
    have h:0<1-t:=sub_pos.2 ht.2
    change P.B i ((P.B i).symm ((1-t:ℝ):ℂ))≠0∧‖P.B i ((P.B i).symm ((1-t:ℝ):ℂ))‖≤1
    rw[(P.B i).apply_symm_apply,norm_real,Real.norm_of_nonneg h.le]
    exact ⟨Complex.ofReal_ne_zero.2 h.ne',by linarith[ht.1]⟩
  · simp[PcExRadial,PcExRim,PcExCoord]
  · simp[PcExRadial,PcExMark]

theorem actual_PcEx_piece_in_punctured {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(hr:1<r):
    pieDomain P.A P.B r⊆PcExPunctured P:=by
  intro z hz ⟨i,hi⟩
  have h:=hz.2 i
  rw[←hi,(P.B i).apply_symm_apply,norm_zero] at h
  exact h.not_ge (one_div_pos.2 (zero_lt_one.trans hr)).le

private theorem actual_landed_prepend {O:Set ℂ}{a b c:ℂ}{f g:ℝ→ℂ}
    (F:FullPath O a b f)(G:LandedPath O b c g):LandedPath O a c (join f g):=by
  refine ⟨join_continuous F.1 G.1 (F.2.2.2.trans G.2.2.1.symm),?_,
    (join_zero _ _).trans F.2.2.1,(join_one _ _).trans G.2.2.2⟩
  intro t ht
  by_cases h:t≤1/2
  · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h];exact F.2.1 ⟨by linarith[ht.1],by linarith⟩
  · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h];exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩

private theorem full_mono' {X Y:Set ℂ}{a b:ℂ}{f:ℝ→ℂ}
    (F:FullPath X a b f)(h:X⊆Y):FullPath Y a b f:=⟨F.1,F.2.1.mono_right h,F.2.2⟩

/-- Actual high-arm cofinal extension is the sole exterior
reference input; it comes from extending the same registered
high rays, not choosing independently lifted access angles. -/
def PcExExteriorAccessExtension {ι:Type*}{r:ℝ}
    (P Q:RoundAtlas ι r)(F:ℂ≃ₜℂ)(τ τ':ι→ℝ→ℂ):Prop:=
  ∀R>0,∃o o':ℂ,∃ω ω':ℝ→ℂ,R≤‖o‖∧F o=o'∧
    FullPath (PcExActualPeripheral P none) o (PcExRim P none) ω∧
    FullPath (PcExActualPeripheral Q none) o' (PcExRim Q none) ω'∧
    ∀i,Lnd (PcExPunctured Q)
      (F∘join ω (join (τ i) (PcExRadial P i)))
      (join ω' (join (τ' i) (PcExRadial Q i)))

theorem actual_PcEx_from_actual_marked_access_classes
    {ι:Type*}[Fintype ι]{r:ℝ}(P Q:RoundAtlas ι r)(hr:1<r)
    (F:ℂ≃ₜℂ){bF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F bF)
    (hPQ:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P i) β)
    (hQQ:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord Q i) β)
    (hMark:∀i,F ((PcExCoord P i).symm 0)=(PcExCoord Q i).symm 0)
    (τ τ':ι→ℝ→ℂ)
    (hτ:∀i,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some i)) (τ i))
    (hτ':∀i,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some i)) (τ' i))
    (hAccess:PcExExteriorAccessExtension P Q F τ τ'):
    ∃G:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G β∧
      (∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z))∧
      (∀i,Lnd (PcExPunctured Q) (G∘τ i) (τ' i)):=by
  classical
  have hrp:0<r:=zero_lt_one.trans hr
  obtain ⟨s,t,S,T,G,β,γ,b,hS,hT,hG,hSO,hTO,hFix,hSE,hTE,hSout,hTout,hGG,hLow,hGMark⟩:=
    actual_PcEx_all_collar_alignment P Q hr F hF hPQ hQQ hMark
  obtain ⟨A,hAmark⟩:=actual_PcEx_global_side_correction_isotopy P hr s S hSO (fun i=>(hFix i).1) hSE hSout
  obtain ⟨B,hBmark⟩:=actual_PcEx_global_side_correction_isotopy Q hr t T hTO (fun i=>(hFix i).2) hTE hTout
  obtain ⟨I,J,hIc,hJc,hIJ,hJI,hI0,hI1,hIm,hFar⟩:=
    actual_PcEx_comparison_marked_isotopy F S T G A B hGG (PcExMark P) (PcExMark Q)
      (fun i=>hMark (some i)) hAmark hBmark
  let K:={z:ℂ|‖Q.A z‖≤1}
  have hK:IsCompact K:=by
    change IsCompact {z:ℂ|‖Q.A z‖≤1}
    have he:{z:ℂ|‖Q.A z‖≤1}=Q.A.symm '' closedBall 0 1:=by rw[←Q.A.symm.preimage_symm];ext z;exact mem_closedBall_zero_iff.symm
    rw[he];exact (isCompact_closedBall _ _).image Q.A.symm.continuous
  obtain ⟨R,hR,hRfar⟩:=hFar K hK
  obtain ⟨o,o',ω,ω',ho,hoo',hω,hω',hCmp⟩:=hAccess R hR
  let O:=PcExPunctured Q
  have hτO(i:ι):FullPath (PcExPunctured P) (PcExRim P none) (PcExRim P (some i)) (τ i):=
    full_mono' (hτ i) (actual_PcEx_piece_in_punctured P hr)
  have hτO'(i:ι):FullPath O (PcExRim Q none) (PcExRim Q (some i)) (τ' i):=
    full_mono' (hτ' i) (actual_PcEx_piece_in_punctured Q hr)
  have hImap(s':ℝ)(hs':s'∈I₁):MapsTo (fun z=>I (s',z)) (PcExPunctured P) O:=by
    intro z hz he
    obtain ⟨i,hi⟩:=he
    have hEq:=congrArg (fun y=>J (s',y)) (hi.symm.trans (hIm s' hs' i).symm)
    rw[hIJ s' hs',hIJ s' hs'] at hEq
    exact hz ⟨i,hEq.symm⟩
  have hGmap:MapsTo G (PcExPunctured P) O:=fun z hz=>by rw[←hI1 z];exact hImap 1 oI hz
  have hRimG(i:Option ι):G (PcExRim P i)=PcExRim Q i:=by
    have hz:PcExRim P i∈PcExClosedLow P i:=by
      cases i with
      | none=>change 1≤‖P.A (P.A.symm 1)‖;simp
      | some i=>change ‖P.B i ((P.B i).symm 1)‖≤1;simp
    rw[hLow i _ hz]
    change (PcExCoord Q i).symm (PcExCoord P i ((PcExCoord P i).symm 1))=(PcExCoord Q i).symm 1
    rw[(PcExCoord P i).apply_symm_apply]
  have hGouter:MapsTo G (PcExActualPeripheral P none) (PcExActualPeripheral Q none):=by
    intro z hz
    have hz':z∈PcExClosedLow P none:=hz
    rw[hLow none z hz']
    change 1≤‖Q.A (Q.A.symm (P.A z))‖
    rw[Q.A.apply_symm_apply];exact hz'
  let move:ℝ→ℂ:=fun s=>I (s,o)
  have hMove:FullPath (PcExActualPeripheral Q none) o' (G o) move:=by
    refine ⟨hIc.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs=>⟨hs,mem_univ _⟩),?_,
      (hI0 o).trans hoo',hI1 o⟩
    intro s hs
    change 1≤‖Q.A (I (s,o))‖
    exact le_of_lt (lt_of_not_ge (hRfar s hs o ho))
  have hGω:FullPath (PcExActualPeripheral Q none) (G o) (PcExRim Q none) (G∘ω):=by
    have h:=hω.compOn G.continuous.continuousOn hGouter
    simpa[hRimG] using h
  let u:=join move (G∘ω)
  have hUouter:FullPath (PcExActualPeripheral Q none) o' (PcExRim Q none) u:=hMove.cat hGω
  have hGτ(i:ι):FullPath O (PcExRim Q none) (PcExRim Q (some i)) (G∘τ i):=by
    have h:=(hτO i).compOn G.continuous.continuousOn hGmap
    simpa[hRimG] using h
  have hRadG(i:ι):EqOn (G∘PcExRadial P i) (PcExRadial Q i) I₁:=by
    intro q hq
    have hz:PcExRadial P i q∈PcExClosedLow P (some i):=by
      change ‖P.B i ((P.B i).symm ((1-q:ℝ):ℂ))‖≤1
      rw[(P.B i).apply_symm_apply,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hq.2)];linarith[hq.1]
    rw[Function.comp_apply,hLow (some i) _ hz]
    change (Q.B i).symm (P.B i ((P.B i).symm ((1-q:ℝ):ℂ)))=_
    rw[(P.B i).apply_symm_apply]
    rfl
  have hRadP(i:ι):LandedPath (PcExPunctured P) (PcExRim P (some i)) (PcExMark P i) (PcExRadial P i):=
    let R:=actual_PcEx_radial_landed P i
    ⟨R.1,R.2.1.mono_right (actual_peripheral_in_punctured P hr (some i)),R.2.2⟩
  have hRadQ(i:ι):LandedPath O (PcExRim Q (some i)) (PcExMark Q i) (PcExRadial Q i):=
    let R:=actual_PcEx_radial_landed Q i
    ⟨R.1,R.2.1.mono_right (actual_peripheral_in_punctured Q hr (some i)),R.2.2⟩
  have hClass(i:ι):Lnd O (join u (join (G∘τ i) (PcExRadial Q i)))
      (join ω' (join (τ' i) (PcExRadial Q i))):=by
    let E:=join ω (join (τ i) (PcExRadial P i))
    have hE:LandedPath (PcExPunctured P) o (PcExMark P i) E:=
      actual_landed_prepend (full_mono' hω (actual_peripheral_in_punctured P hr none))
        (actual_landed_prepend (hτO i) (hRadP i))
    have hMoving:=actual_PcEx_moving_marked_landed_map hIc hI0 hI1 hImap hE (fun s hs=>hIm s hs i)
    have hRaw:=hMoving.symm.trans (hCmp i)
    have hSplit:Lnd O (join move (join (G∘ω) (join (G∘τ i) (PcExRadial Q i))))
      (join ω' (join (τ' i) (PcExRadial Q i))):=by
      apply hRaw.congr ?_ (fun _ _=>rfl)
      intro t ht
      by_cases h:t≤1/2
      · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h,move]
      · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h,Function.comp_apply,E]
        by_cases h':2*t-1≤1/2
        · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h']
        · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h']
          by_cases h'':2*(2*t-1)-1≤1/2
          · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h'']
          · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h'']
            exact hRadG i ⟨by linarith,by linarith[ht.2]⟩
    have hAssoc:=actual_landed_concat_assoc (full_mono' hMove (actual_peripheral_in_punctured Q hr none))
      (full_mono' hGω (actual_peripheral_in_punctured Q hr none)) (actual_landed_prepend (hGτ i) (hRadQ i))
    exact hAssoc.trans hSplit
  let U:=fun i:ι=>{z:ℂ|‖Q.B i z‖<1}
  have hU:∀i,IsOpen (U i):=fun i=>isOpen_lt (Q.B i).continuous.norm continuous_const
  have hUM:∀i,PcExMark Q i∈U i:=by intro i;change ‖Q.B i ((Q.B i).symm 0)‖<1;simp
  have hUB:∀i,U i∩O⊆PcExActualPeripheral Q (some i):=by
    intro i z hz
    have hn:Q.B i z≠0:=by
      intro h
      have he:z=(Q.B i).symm 0:=(Q.B i).injective (by rw[h,(Q.B i).apply_symm_apply])
      exact hz.2 ⟨i,he.symm⟩
    exact ⟨hn,hz.1.le⟩
  obtain ⟨hOuter,l,hl,hClasses⟩:=actual_PcEx_common_outer_and_inner_peripherals hUouter hω'
    (actual_peripheral_in_punctured Q hr none)
    (fun i=>PcExRim Q (some i)) (PcExMark Q) (fun i=>G∘τ i) τ' (PcExRadial Q)
    U (fun i=>PcExActualPeripheral Q (some i)) hGτ hτO' (actual_PcEx_radial_landed Q)
    (fun i=>actual_peripheral_in_punctured Q hr (some i)) hU hUM hUB hClass
  obtain ⟨T',b',hT',hT'low,hCorrect⟩:=actual_PcEx_cancel_all_peripheral_twists Q hr hQQ
    (fun i=>G∘τ i) τ' (join (reversePath u) ω') l hGτ hτO' hOuter hl hClasses
  let G':=G.trans T'
  obtain ⟨b'',hG',_⟩:=actual_qc_comp_bound hT' hG
  refine ⟨G',b'',hG',?_,fun i=>hCorrect i⟩
  intro i z hz
  have hQlow:G z∈PcExClosedLow Q i:=by
    rw[hLow i z hz]
    cases i with
    | none=>change 1≤‖Q.A (Q.A.symm (P.A z))‖;rw[Q.A.apply_symm_apply];exact hz
    | some i=>change ‖Q.B i ((Q.B i).symm (P.B i z))‖≤1;rw[(Q.B i).apply_symm_apply];exact hz
  change T' (G z)=_
  rw[hT'low _ _ hQlow,hLow i z hz]

end GeneralMultibrot.ActualB14PieceQc
