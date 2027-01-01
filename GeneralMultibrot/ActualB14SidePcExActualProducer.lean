/-  The two actual physical Side piece producers consume the same
finite Cmp homeomorphism F, the originally selected marked covers,
and the literal high ray, not a new comparison or arbitrary lifts. -/
module
public import GeneralMultibrot.ActualB14PcExCofinalAccessExtension
public import GeneralMultibrot.ActualB14PcExRelativeMapProducer
public import GeneralMultibrot.ActualB14SidePcExComparisonInputs
public import GeneralMultibrot.ActualB14SidePhysicalPiecePackets
public import GeneralMultibrot.ActualB14SidePhysicalChildCardBound
public import GeneralMultibrot.ActualB14PieceQcFiniteCardUniformity
public import GeneralMultibrot.ActualB14PieceQcRelativeLiftClass
public import GeneralMultibrot.ActualB14UniformSewnMetricConsumer
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 7000000

lemma actual_side_scaled_qc (χ:ℂ≃ₜℂ)(hχ:ActualSideQC χ){«λ»:ℝ}(hLambdaArg:0<«λ»):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (sideScaleChart χ hLambdaArg) β:=by
  obtain ⟨β,hβ⟩:=hχ.1
  obtain ⟨γ,hγ,_⟩:=actual_affine_QC_one (a:=(«λ»:ℂ)) (Complex.ofReal_ne_zero.2 hLambdaArg.ne') 0
  obtain ⟨η,hη,_⟩:=actual_qc_comp_bound hγ hβ
  exact ⟨η,by convert hη using 1;ext z;change («λ»:ℂ)*χ z=(«λ»:ℂ)*χ z+0;simp⟩

lemma actual_side_round_normalizer_qc (x:ℂ){s:ℝ}(hs:0<s):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (sideNormalizer x s hs) β:=by
  obtain ⟨β,hβ,_⟩:=actual_affine_QC_one (a:=(s:ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')) (-((s:ℂ)⁻¹*x))
  exact ⟨β,by convert hβ using 1;ext z;rw[side_normalizer_formula];ring⟩

variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l bound:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l bound δ)(S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

include B
lemma actual_side_pcEx_outer_path {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ){ι:Type*}(P:RoundAtlas ι r)(j i:ℕ)(hi:i<p (l*j))
    (hA:P.A=sideScaleChart (U.χ j i) (zero_lt_one.trans_le (hr.le.trans hΛ))):
    FullPath (PcExActualPeripheral P none) (actualSideStart hd c δ i) (PcExRim P none)
      (join (U.ω j i) (physicalChartRadial (U.χ j i) Λ)):=by
  have hi':i<p (l*j+1):=hi.trans_le (B.mono.monotone (Nat.le_succ _))
  have hw:=U.ω_pth j i hi'
  rw[Nat.mod_eq_of_lt hi] at hw
  have hω:FullPath (PcExActualPeripheral P none) (actualSideStart hd c δ i) ((U.χ j i).symm 1) (U.ω j i):=hw.mono (by
    intro z hz
    change 1≤‖P.A z‖
    rw[hA,sideScaleChart_norm]
    exact hz.1.trans (le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ)))
  have hRad:=actual_chart_radial_bridge_path (U.χ j i) (hr.le.trans hΛ)
  have hRad':FullPath (PcExActualPeripheral P none) ((U.χ j i).symm 1) (PcExRim P none) (physicalChartRadial (U.χ j i) Λ):=by
    have h:=hRad.mono (show {z:ℂ|1≤Λ*‖U.χ j i z‖∧‖U.χ j i z‖≤1}⊆PcExActualPeripheral P none by
      intro z hz;change 1≤‖P.A z‖;rw[hA,sideScaleChart_norm];exact hz.1)
    simpa [PcExRim,PcExCoord,hA,sideScaleChart_symm_one,Complex.ofReal_div] using h
  exact hω.cat hRad'


theorem actual_side_middle_pcEx_actual_producer
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(hC:0≤C)
    (F:ℂ≃ₜℂ)(hF:ActualSideQC F)(J j i:ℕ)(hj:j+1≤J)(hi:i<p (l*j))
    (hExt:∀t≥δ,∀A:ℝ,F (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))
    (hMark:∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)
    (hE:∀k<p (l*(j+1)),Lnd (finitePostcritical d b (p (l*(j+1)+1)))ᶜ
        (F∘S.Eaux (j+1) k) (T.Eaux (j+1) k))
    (hW:∀k<p (l*(j+1)),k%p (l*j)=i→Lnd (finitePostcritical d b (p (l*J+1)))ᶜ
        (F∘S.w j i (actualSideParent p l j k)) (T.w j i (actualSideParent p l j k))):
    ∃A A':PhysicalPieceInput (SideMiddleIndex p l j i) r R C,
      A.atlas=actual_side_middle_round_atlas S.toActualSideMetrics (hr.le.trans hΛ) j i hi∧
      A'.atlas=actual_side_middle_round_atlas T.toActualSideMetrics (hr.le.trans hΛ) j i hi∧
      (∀k,∃u:ℝ→ℂ,FullPath (ball (0:ℂ) 1) 0 (A.data.u (some k)) u∧EqOn (A.data.p∘u) (S.τ j (sideMidIndexVal k)) (Icc 0 1))∧
      (∀k,∃u:ℝ→ℂ,FullPath (ball (0:ℂ) 1) 0 (A'.data.u (some k)) u∧EqOn (A'.data.p∘u) (T.τ j (sideMidIndexVal k)) (Icc 0 1))∧
      ∃K:ℝ,∃D:RelativeMap A.data.toRegion A'.data.toRegion K,∀k,D.L (A.data.u k)=A'.data.u k:=by
  let hΛ1:1≤Λ:=hr.le.trans hΛ
  let I:=SideMiddleIndex p l j i
  let P:=actual_side_middle_round_atlas S.toActualSideMetrics hΛ1 j i hi
  let Q:=actual_side_middle_round_atlas T.toActualSideMetrics hΛ1 j i hi
  obtain ⟨A,hA,hA0,hU⟩:=actual_side_middle_physical_packet B S.toActualSideMetrics hr hΛ1 hC j i hi
  obtain ⟨A',hA',hA'0,hV⟩:=actual_side_middle_physical_packet B T.toActualSideMetrics hr hΛ1 hC j i hi
  have hN:p (l*(j+1))≤p (l*J+1):=B.mono.monotone (by exact (Nat.mul_le_mul_left l hj).trans (Nat.le_succ _))
  have hPi:∀k:I, (P.B k).symm 0=actualSideMark d a (sideMidIndexVal k):=by
    intro k
    apply (P.B k).injective;rw[(P.B k).apply_symm_apply];exact (S.zero (j+1) _ k.1.2).symm
  have hQi:∀k:I, (Q.B k).symm 0=actualSideMark d b (sideMidIndexVal k):=by
    intro k
    apply (Q.B k).injective;rw[(Q.B k).apply_symm_apply];exact (T.zero (j+1) _ k.1.2).symm
  have hMark':∀k,F ((PcExCoord P k).symm 0)=(PcExCoord Q k).symm 0:=by
    rintro (_|k)
    · have he:P.A.symm 0=actualSideMark d a i:=by
        apply P.A.injective;rw[P.A.apply_symm_apply];change 0=(Λ:ℂ)*S.χ j i (actualSideMark d a i);rw[S.zero j i hi,mul_zero]
      have he':Q.A.symm 0=actualSideMark d b i:=by
        apply Q.A.injective;rw[Q.A.apply_symm_apply];change 0=(Λ:ℂ)*T.χ j i (actualSideMark d b i);rw[T.zero j i hi,mul_zero]
      change F (P.A.symm 0)=Q.A.symm 0
      rw[he,he'];exact hMark i (hi.trans_le (B.mono.monotone (by exact Nat.le_trans (Nat.mul_le_mul_left l (Nat.le_trans (Nat.le_succ j) hj)) (Nat.le_succ _))))
    · change F ((P.B k).symm 0)=(Q.B k).symm 0
      rw[hPi,hQi];exact hMark _ (k.1.2.trans_le hN)
  have hMap:MapsTo F (PcExPunctured P) (PcExPunctured Q):=by
    intro z hz hbad
    obtain ⟨k,hk⟩:=hbad
    apply hz
    exact ⟨k,F.injective ((hMark' (some k)).trans hk)⟩
  have hSubset:(finitePostcritical d b (p (l*(j+1))))ᶜ⊆PcExPunctured Q:=by
    intro z hz hbad
    obtain ⟨k,hk⟩:=hbad
    apply hz
    exact ⟨sideMidIndexVal k+1,⟨by omega,by have hh:=k.1.2;change sideMidIndexVal k<p (l*(j+1)) at hh;omega⟩,(hQi k).symm.trans hk⟩
  have hPQ:∀k,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P k) β:=by
    rintro (_|k)
    · exact actual_side_scaled_qc _ (S.qc j i hi) (zero_lt_one.trans_le hΛ1)
    · exact (S.qc (j+1) _ k.1.2).1
  have hQQ:∀k,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord Q k) β:=by
    rintro (_|k)
    · exact actual_side_scaled_qc _ (T.qc j i hi) (zero_lt_one.trans_le hΛ1)
    · exact (T.qc (j+1) _ k.1.2).1
  have hSpth:∀k:I,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some k)) (S.τ j (sideMidIndexVal k)):=by
    intro k
    have h:=(S.τ_pth j (sideMidIndexVal k) (k.1.2.trans_le (B.mono.monotone (Nat.le_succ _))))
    have hki:(sideMidIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    rw[Nat.mod_eq_of_lt (show sideMidIndexVal k<p (l*(j+1)) from k.1.2)] at h
    rw[show pieDomain P.A P.B r=_ from actual_side_middle_round_atlas_domain S.toActualSideMetrics hΛ1 j i hi]
    change FullPath _ (P.A.symm 1) ((P.B k).symm 1) _
    rw[show P.A.symm 1=(S.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ1)]
    exact h
  have hTpth:∀k:I,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some k)) (T.τ j (sideMidIndexVal k)):=by
    intro k
    have h:=(T.τ_pth j (sideMidIndexVal k) (k.1.2.trans_le (B.mono.monotone (Nat.le_succ _))))
    have hki:(sideMidIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    rw[Nat.mod_eq_of_lt (show sideMidIndexVal k<p (l*(j+1)) from k.1.2)] at h
    rw[show pieDomain Q.A Q.B r=_ from actual_side_middle_round_atlas_domain T.toActualSideMetrics hΛ1 j i hi]
    change FullPath _ (Q.A.symm 1) ((Q.B k).symm 1) _
    rw[show Q.A.symm 1=(T.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ1)]
    exact h
  let ω:=join (S.ω j i) (physicalChartRadial (S.χ j i) Λ)
  let ω':=join (T.ω j i) (physicalChartRadial (T.χ j i) Λ)
  have hω:=actual_side_pcEx_outer_path B S hr hΛ P j i hi rfl
  have hω':=actual_side_pcEx_outer_path B T hr hΛ Q j i hi rfl
  have hCmp:∀k:I,Lnd (PcExPunctured Q)
      (F∘join ω (join (S.τ j (sideMidIndexVal k)) (PcExRadial P k)))
      (join ω' (join (T.τ j (sideMidIndexVal k)) (PcExRadial Q k))):=by
    intro k
    have h:=actual_side_middle_pcEx_comparison B S T ha hb hr hΛ F J j (sideMidIndexVal k) hj k.1.2 hExt hMark (hE _ k.1.2)
      (by rw[show sideMidIndexVal k%p (l*j)=i from k.2];exact hW _ k.1.2 k.2)
    have hki:(sideMidIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    exact h.mono hSubset
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hu:δ≤(d:ℝ)^i*δ:=by simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le
  have hAccess:=actual_PcEx_extend_literal_Side_high_ray B S.toActualSideMetrics T.toActualSideMetrics ha hb hr hΛ P Q j i hi
    (sideScaleChart_norm (S.χ j i) (zero_lt_one.trans_le hΛ1)) (sideScaleChart_norm (T.χ j i) (zero_lt_one.trans_le hΛ1)) F hMap hExt
    (fun k:I=>S.τ j (sideMidIndexVal k)) (fun k:I=>T.τ j (sideMidIndexVal k)) hSpth hTpth hu 0 ω ω' hω hω' hCmp
  obtain ⟨β,hβ⟩:=hF.1
  have hPA:A.atlas=P:=hA
  have hQA:A'.atlas=Q:=hA'
  have hAO:A.data.O=pieDomain P.A P.B r:=by simpa only[hPA] using A.region
  have hBO:A'.data.O=pieDomain Q.A Q.B r:=by simpa only[hQA] using A'.region
  have hAφ:A.data.φ=pieCollar P.A P.B:=by simpa only[hPA] using A.collar
  have hBφ:A'.data.φ=pieCollar Q.A Q.B:=by simpa only[hQA] using A'.collar
  obtain ⟨K,D,hD⟩:=actual_PcEx_relative_map_producer P Q hr F hβ hPQ hQQ hMark'
    _ _ hSpth hTpth hAccess A.data A'.data hAO hBO hAφ hBφ A.p0 A'.p0 hA0 hA'0 hU hV
  exact ⟨A,A',hA,hA',hU,hV,K,D,hD⟩

theorem actual_side_last_pcEx_actual_producer
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(hC:0≤C)
    (F:ℂ≃ₜℂ)(hF:ActualSideQC F)(J j i:ℕ)(hj:j≤J)(hi:i<p (l*j))
    (hExt:∀t≥δ,∀A:ℝ,F (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))
    (hMark:∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)
    (hE:∀k<p (l*j+1),Lnd (finitePostcritical d b (p (l*j+1)))ᶜ
        (F∘S.Eaux j k) (T.Eaux j k))
    (hW:∀k<p (l*j+1),k%p (l*j)=i→Lnd (finitePostcritical d b (p (l*J+1)))ᶜ
        (F∘S.w j i k) (T.w j i k)):
    ∃A A':PhysicalPieceInput (SideLastIndex p l j i) r R C,
      A.atlas=actual_side_last_round_atlas S.toActualSideMetrics (hr.le.trans hΛ) j i hi∧
      A'.atlas=actual_side_last_round_atlas T.toActualSideMetrics (hr.le.trans hΛ) j i hi∧
      (∀k,∃u:ℝ→ℂ,FullPath (ball (0:ℂ) 1) 0 (A.data.u (some k)) u∧EqOn (A.data.p∘u) (S.σ j (sideLastIndexVal k)) (Icc 0 1))∧
      (∀k,∃u:ℝ→ℂ,FullPath (ball (0:ℂ) 1) 0 (A'.data.u (some k)) u∧EqOn (A'.data.p∘u) (T.σ j (sideLastIndexVal k)) (Icc 0 1))∧
      ∃K:ℝ,∃D:RelativeMap A.data.toRegion A'.data.toRegion K,∀k,D.L (A.data.u k)=A'.data.u k:=by
  let hΛ1:1≤Λ:=hr.le.trans hΛ
  let I:=SideLastIndex p l j i
  let P:=actual_side_last_round_atlas S.toActualSideMetrics hΛ1 j i hi
  let Q:=actual_side_last_round_atlas T.toActualSideMetrics hΛ1 j i hi
  obtain ⟨A,hA,hA0,hU⟩:=actual_side_last_physical_packet S.toActualSideMetrics hr hΛ1 hC j i hi
  obtain ⟨A',hA',hA'0,hV⟩:=actual_side_last_physical_packet T.toActualSideMetrics hr hΛ1 hC j i hi
  have hN:p (l*j+1)≤p (l*J+1):=B.mono.monotone (by exact Nat.succ_le_succ (Nat.mul_le_mul_left l hj))
  have hPi:∀k:I, (P.B k).symm 0=actualSideMark d a (sideLastIndexVal k):=by
    intro k
    change (sideNormalizer _ _ (S.ρ_pos j _ k.1.2)).symm 0=_;rw[side_normalizer_inverse,mul_zero,zero_add]
  have hQi:∀k:I, (Q.B k).symm 0=actualSideMark d b (sideLastIndexVal k):=by
    intro k
    change (sideNormalizer _ _ (T.ρ_pos j _ k.1.2)).symm 0=_;rw[side_normalizer_inverse,mul_zero,zero_add]
  have hMark':∀k,F ((PcExCoord P k).symm 0)=(PcExCoord Q k).symm 0:=by
    rintro (_|k)
    · have he:P.A.symm 0=actualSideMark d a i:=by
        apply P.A.injective;rw[P.A.apply_symm_apply];change 0=(Λ:ℂ)*S.χ j i (actualSideMark d a i);rw[S.zero j i hi,mul_zero]
      have he':Q.A.symm 0=actualSideMark d b i:=by
        apply Q.A.injective;rw[Q.A.apply_symm_apply];change 0=(Λ:ℂ)*T.χ j i (actualSideMark d b i);rw[T.zero j i hi,mul_zero]
      change F (P.A.symm 0)=Q.A.symm 0
      rw[he,he'];exact hMark i (hi.trans_le (B.mono.monotone (by exact (Nat.mul_le_mul_left l hj).trans (Nat.le_succ _))))
    · change F ((P.B k).symm 0)=(Q.B k).symm 0
      rw[hPi,hQi];exact hMark _ (k.1.2.trans_le hN)
  have hMap:MapsTo F (PcExPunctured P) (PcExPunctured Q):=by
    intro z hz hbad
    obtain ⟨k,hk⟩:=hbad
    apply hz
    exact ⟨k,F.injective ((hMark' (some k)).trans hk)⟩
  have hSubset:(finitePostcritical d b (p (l*j+1)))ᶜ⊆PcExPunctured Q:=by
    intro z hz hbad
    obtain ⟨k,hk⟩:=hbad
    apply hz
    exact ⟨sideLastIndexVal k+1,⟨by omega,by have hh:=k.1.2;change sideLastIndexVal k<p (l*j+1) at hh;omega⟩,(hQi k).symm.trans hk⟩
  have hPQ:∀k,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P k) β:=by
    rintro (_|k)
    · exact actual_side_scaled_qc _ (S.qc j i hi) (zero_lt_one.trans_le hΛ1)
    · exact actual_side_round_normalizer_qc _ (S.ρ_pos j _ k.1.2)
  have hQQ:∀k,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord Q k) β:=by
    rintro (_|k)
    · exact actual_side_scaled_qc _ (T.qc j i hi) (zero_lt_one.trans_le hΛ1)
    · exact actual_side_round_normalizer_qc _ (T.ρ_pos j _ k.1.2)
  have hSpth:∀k:I,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some k)) (S.σ j (sideLastIndexVal k)):=by
    intro k
    have h:=(S.σ_pth j (sideLastIndexVal k) k.1.2)
    have hki:(sideLastIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    
    rw[show pieDomain P.A P.B r=_ from actual_side_last_round_atlas_domain S.toActualSideMetrics hΛ1 j i hi]
    change FullPath _ (P.A.symm 1) ((P.B k).symm 1) _
    rw[show P.A.symm 1=(S.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ1)]
    change FullPath _ _ ((sideNormalizer _ _ (S.ρ_pos j _ k.1.2)).symm 1) _;rw[side_normalizer_inverse,mul_one,add_comm];exact h
  have hTpth:∀k:I,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some k)) (T.σ j (sideLastIndexVal k)):=by
    intro k
    have h:=(T.σ_pth j (sideLastIndexVal k) k.1.2)
    have hki:(sideLastIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    
    rw[show pieDomain Q.A Q.B r=_ from actual_side_last_round_atlas_domain T.toActualSideMetrics hΛ1 j i hi]
    change FullPath _ (Q.A.symm 1) ((Q.B k).symm 1) _
    rw[show Q.A.symm 1=(T.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ1)]
    change FullPath _ _ ((sideNormalizer _ _ (T.ρ_pos j _ k.1.2)).symm 1) _;rw[side_normalizer_inverse,mul_one,add_comm];exact h
  let ω:=join (S.ω j i) (physicalChartRadial (S.χ j i) Λ)
  let ω':=join (T.ω j i) (physicalChartRadial (T.χ j i) Λ)
  have hω:=actual_side_pcEx_outer_path B S hr hΛ P j i hi rfl
  have hω':=actual_side_pcEx_outer_path B T hr hΛ Q j i hi rfl
  have hCmp:∀k:I,Lnd (PcExPunctured Q)
      (F∘join ω (join (S.σ j (sideLastIndexVal k)) (PcExRadial P k)))
      (join ω' (join (T.σ j (sideLastIndexVal k)) (PcExRadial Q k))):=by
    intro k
    have h:=actual_side_last_pcEx_comparison B S T hr hΛ F j (sideLastIndexVal k) k.1.2 (fun k hk=>hMark k (hk.trans_le hN)) (hE _ k.1.2)
      (by rw[show sideLastIndexVal k%p (l*j)=i from k.2];exact (hW _ k.1.2 k.2).mono (actual_side_prefix_compl_mono hN))
    have hki:(sideLastIndexVal k%p (l*j)=i):=k.2
    rw[hki] at h
    rw [show PcExRadial P k = fun t:ℝ => actualSideMark d a (sideLastIndexVal k) +
          ((1-t:ℝ):ℂ) * S.ρ j (sideLastIndexVal k) by
          funext t; simp [PcExRadial,P,actual_side_last_round_atlas,side_normalizer_inverse,add_comm,mul_comm],
        show PcExRadial Q k = fun t:ℝ => actualSideMark d b (sideLastIndexVal k) +
          ((1-t:ℝ):ℂ) * T.ρ j (sideLastIndexVal k) by
          funext t; simp [PcExRadial,Q,actual_side_last_round_atlas,side_normalizer_inverse,add_comm,mul_comm]]
    simpa [ω,ω',Complex.ofReal_mul,add_comm,mul_comm] using h.mono hSubset
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hu:δ≤(d:ℝ)^i*δ:=by simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le
  have hAccess:=actual_PcEx_extend_literal_Side_high_ray B S.toActualSideMetrics T.toActualSideMetrics ha hb hr hΛ P Q j i hi
    (sideScaleChart_norm (S.χ j i) (zero_lt_one.trans_le hΛ1)) (sideScaleChart_norm (T.χ j i) (zero_lt_one.trans_le hΛ1)) F hMap hExt
    (fun k:I=>S.σ j (sideLastIndexVal k)) (fun k:I=>T.σ j (sideLastIndexVal k)) hSpth hTpth hu 0 ω ω' hω hω' hCmp
  obtain ⟨β,hβ⟩:=hF.1
  have hPA:A.atlas=P:=hA
  have hQA:A'.atlas=Q:=hA'
  have hAO:A.data.O=pieDomain P.A P.B r:=by simpa only[hPA] using A.region
  have hBO:A'.data.O=pieDomain Q.A Q.B r:=by simpa only[hQA] using A'.region
  have hAφ:A.data.φ=pieCollar P.A P.B:=by simpa only[hPA] using A.collar
  have hBφ:A'.data.φ=pieCollar Q.A Q.B:=by simpa only[hQA] using A'.collar
  obtain ⟨K,D,hD⟩:=actual_PcEx_relative_map_producer P Q hr F hβ hPQ hQQ hMark'
    _ _ hSpth hTpth hAccess A.data A'.data hAO hBO hAφ hBφ A.p0 A'.p0 hA0 hA'0 hU hV
  exact ⟨A,A',hA,hA',hU,hV,K,D,hD⟩


theorem actual_side_middle_piece_all_positive {c:ℂ}(U:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    actualSideChartChildPiece p l U.χ r Λ j i⊆(positivePostcritical d c)ᶜ:=by
  let loc:Fin (p (l*(j+1)))→Fin (p (l*j)):=fun k=>⟨k%p (l*j),Nat.mod_lt _ (side_period_pos B _)⟩
  intro z hz
  exact actual_chart_child_piece_avoids_all_marks (fun k:Fin (p (l*j))=>U.χ j k)
    (fun k:Fin (p (l*(j+1)))=>U.χ (j+1) k) loc hr hΛ
    (fun a b hne=>U.sib j a a.2 b b.2 (fun h=>hne (Fin.ext h)))
    (fun k z hz=>U.nest j k k.2 z hz) (actual_side_positive_census B U (j+1))
    ⟨i,hi⟩ hz.1 (fun k h=>hz.2 k k.2 (congrArg Fin.val h))

theorem actual_side_last_piece_full_prefix {c:ℂ}(U:ActualSideMetrics hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    actualSideChartLastPiece d c p l U.χ U.ρ r Λ j i⊆(finitePostcritical d c (p (l*j+1)))ᶜ:=by
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have hr1:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  intro z hz hBad
  obtain ⟨k,hk,he⟩:=actual_side_finite_mark_index hBad
  by_cases hEq:k%p (l*j)=i
  · have h:=hz.2 k hk hEq
    rw[he,sub_self,norm_zero] at h
    exact (not_lt_of_ge (div_nonneg (U.ρ_pos j k hk).le (zero_lt_one.trans hr).le)) h
  · have hχ:‖U.χ j (k%p (l*j)) z‖<r:=((le_mul_of_one_le_left (norm_nonneg _) hΛ1).trans (he ▸ U.orb j k)).trans_lt (hr1.trans hr)
    have hbad:=U.sib j _ (Nat.mod_lt _ (side_period_pos B _)) i hi hEq z hχ
    exact (not_le_of_gt ((le_mul_of_one_le_left (norm_nonneg _) hΛ1).trans_lt hz.1)) hbad

/-- All depths are supplied with one bound. The exact comparison F
is selected ONCE at each finite horizon, never per piece. -/
theorem actual_uniform_side_piece_classes_from_cmp
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(hR:0<R)(hC:0≤C)
    (Cmp:ActualGeneralCmp S T):
    ∃K:ℝ,2≤K∧ActualSideAllPieceClasses S T (hr.le.trans hΛ) K:=by
  classical
  obtain ⟨K,hK,hUniform⟩:=actual_uniform_physical_piece_bounded_cardinality hr hR hC (bound^l)
  refine ⟨K,hK,?_⟩
  intro N
  obtain ⟨F,hF,hExt,hMark,hCmp⟩:=Cmp N
  let hΛ1:1≤Λ:=hr.le.trans hΛ
  have hmid(j:ℕ)(hj:j<N)(i:ℕ)(hi:i<p (l*j)):
      ∃D:ActualRoundLocalMap (actual_side_middle_round_atlas S.toActualSideMetrics hΛ1 j i hi)
        (actual_side_middle_round_atlas T.toActualSideMetrics hΛ1 j i hi) K,
      ∀k:SideMiddleIndex p l j i,Lnd (finitePostcritical d b (p (l*N+1)))ᶜ
        (D.D.H∘S.τ j (sideMidIndexVal k)) (T.τ j (sideMidIndexVal k)):=by
    obtain ⟨A,A',hA,hA',hU,hV,K₀,D₀,hD₀⟩:=
      actual_side_middle_pcEx_actual_producer B S T ha hb hr hΛ hC F hF N j i (by omega) hi hExt hMark
        (fun k hk=> (hCmp (j+1) (by omega) k (hk.trans_le (B.mono.monotone (Nat.le_succ _)))).2.1)
        (by
          intro k hk hkI
          have hk' : k<p (l*(j+1)+1):=hk.trans_le (B.mono.monotone (Nat.le_succ _)); have he:=B.parent j k hk'
          have hi':i<p (l*j+1):=hi.trans_le (B.mono.monotone (Nat.le_succ _))
          exact (hCmp j hj.le i hi').2.2 _ he.1 ((Nat.mod_eq_of_lt hi).trans (he.2.trans hkI).symm))
    obtain ⟨D,hD⟩:=hUniform _ (actual_side_middle_card_bound B j i) A A' ⟨K₀,D₀,hD₀⟩
    let M:ActualRoundLocalMap (actual_side_middle_round_atlas S.toActualSideMetrics hΛ1 j i hi)
        (actual_side_middle_round_atlas T.toActualSideMetrics hΛ1 j i hi) K:=
      ⟨A.data.toRegion,A'.data.toRegion,by simpa only[hA] using A.region,by simpa only[hA'] using A'.region,
        by simpa only[hA] using A.collar,by simpa only[hA'] using A'.collar,D⟩
    refine ⟨M,?_⟩
    intro k
    obtain ⟨u,hu,huEq⟩:=hU k
    obtain ⟨v,hv,hvEq⟩:=hV k
    have hc:=actual_relative_piece_exact_lift_class D (some k) (hD _) hu hv huEq hvEq
    refine hc.mono ?_
    rw[A'.region,hA',actual_side_middle_round_atlas_domain]
    exact (actual_side_middle_piece_all_positive B T.toActualSideMetrics hr hΛ j i hi).trans (compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _))
  have hlast(i:ℕ)(hi:i<p (l*N)):
      ∃D:ActualRoundLocalMap (actual_side_last_round_atlas S.toActualSideMetrics hΛ1 N i hi)
        (actual_side_last_round_atlas T.toActualSideMetrics hΛ1 N i hi) K,
      ∀k:SideLastIndex p l N i,Lnd (finitePostcritical d b (p (l*N+1)))ᶜ
        (D.D.H∘S.σ N (sideLastIndexVal k)) (T.σ N (sideLastIndexVal k)):=by
    obtain ⟨A,A',hA,hA',hU,hV,K₀,D₀,hD₀⟩:=
      actual_side_last_pcEx_actual_producer B S T ha hb hr hΛ hC F hF N N i le_rfl hi hExt hMark
        (fun k hk=> (hCmp N le_rfl k hk).2.1)
        (by
          intro k hk hkI
          
          have hi':i<p (l*N+1):=hi.trans_le (B.mono.monotone (Nat.le_succ _))
          exact (hCmp N le_rfl i hi').2.2 _ hk ((Nat.mod_eq_of_lt hi).trans hkI.symm))
    obtain ⟨D,hD⟩:=hUniform _ (actual_side_last_card_bound B N i) A A' ⟨K₀,D₀,hD₀⟩
    let M:ActualRoundLocalMap (actual_side_last_round_atlas S.toActualSideMetrics hΛ1 N i hi)
        (actual_side_last_round_atlas T.toActualSideMetrics hΛ1 N i hi) K:=
      ⟨A.data.toRegion,A'.data.toRegion,by simpa only[hA] using A.region,by simpa only[hA'] using A'.region,
        by simpa only[hA] using A.collar,by simpa only[hA'] using A'.collar,D⟩
    refine ⟨M,?_⟩
    intro k
    obtain ⟨u,hu,huEq⟩:=hU k
    obtain ⟨v,hv,hvEq⟩:=hV k
    have hc:=actual_relative_piece_exact_lift_class D (some k) (hD _) hu hv huEq hvEq
    refine hc.mono ?_
    rw[A'.region,hA',actual_side_last_round_atlas_domain]
    exact actual_side_last_piece_full_prefix B T.toActualSideMetrics hr hΛ N i hi

  choose M hM using hmid
  choose L hL using hlast
  exact ⟨⟨M,L⟩,hM,hL⟩

end GeneralMultibrot.ActualB14PieceQc
