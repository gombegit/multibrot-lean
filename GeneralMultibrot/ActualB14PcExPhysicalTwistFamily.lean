/- All signed twists in the literal disjoint physical collars.
The one combined actual QC map has the prescribed common outer
trace and each individual inner trace under a globally
continuous finite isotopy fixing every retained puncture. -/
module
public import GeneralMultibrot.ActualB14PcExFractionalTurn
public import GeneralMultibrot.ActualB14PcExFiniteMarkedIsotopy
public import GeneralMultibrot.ActualB14PcExMovingBothEndpoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "J₁"=>Set.prod I₁ (univ:Set ℂ)
set_option maxHeartbeats 5000000

def PcExRim {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(i:Option ι):ℂ:=(PcExCoord P i).symm 1
def PcExMarks {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):Set ℂ:=range (fun i:ι=>(P.B i).symm 0)
def PcExPunctured {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):Set ℂ:=(PcExMarks P)ᶜ
def PcExActualPeripheral {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(i:Option ι):Set ℂ:=
  (PcExCoord P i)⁻¹'roundPeripheral i.isNone

theorem actual_peripheral_in_punctured {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(hr:1<r):
    ∀i,PcExActualPeripheral P i⊆PcExPunctured P:=by
  have hrp:0<r:=zero_lt_one.trans hr
  have hInv:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  rintro (_|i) z hz ⟨j,hj⟩
  · have he:‖P.B j z‖=0:=by rw[←hj,(P.B j).apply_symm_apply,norm_zero]
    have h:=P.nest j z (by rw[he];exact hrp)
    have hz':1≤‖P.A z‖:=hz
    exact not_le_of_gt hInv (hz'.trans h)
  · by_cases he:j=i
    · subst j
      have hz':P.B i z≠0∧‖P.B i z‖≤1:=hz
      exact hz'.1 (by rw[←hj,(P.B i).apply_symm_apply])
    · have hjNorm:‖P.B j z‖=0:=by rw[←hj,(P.B j).apply_symm_apply,norm_zero]
      have h:=P.sib j i he z (by rw[hjNorm];exact hrp)
      have hz':P.B i z≠0∧‖P.B i z‖≤1:=hz
      exact not_le_of_gt hr (h.trans hz'.2)

theorem actual_PcEx_physical_twist_one {ι:Type*}{r:ℝ}
    (P:RoundAtlas ι r)(hr:1<r)(i:Option ι)(k:ℤ)
    {bA:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic (PcExCoord P i) bA):
    ∃T:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T b∧
      ∃J:PcExIsotopy T (PcExSupport P i),
        (∀t∈I₁,J.P (t,PcExRim P i)=(PcExCoord P i).symm (circleLoop k t))∧
        (∀t∈I₁,J.P (t,(PcExCoord P i).symm 0)=(PcExCoord P i).symm 0)∧
        (∀z∈PcExClosedLow P i,T z=z):=by
  let A:=PcExCoord P i
  obtain ⟨T,β,hT,J,hRim,hZero,hLow,hT0⟩:=actual_PcEx_round_twist i.isNone hr k
  let G:=A.trans (T.trans A.symm)
  have hAiEq:hA.1.1.homeomorph (⇑A)=A:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨b',hAi⟩:=hA.inverse_isQCAnalytic
  rw[hAiEq] at hAi
  obtain ⟨b₁,h₁,_⟩:=actual_qc_comp_bound hT hA
  obtain ⟨b,hG,_⟩:=actual_qc_comp_bound hAi h₁
  let S:ℝ × ℂ→ℂ:=fun p=>A.symm (J.P (p.1,A p.2))
  let U:ℝ × ℂ→ℂ:=fun p=>A.symm (J.Q (p.1,A p.2))
  have hSc:ContinuousOn S J₁:=A.symm.continuous.continuousOn.comp
    (J.contP.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,mem_univ _⟩)) (mapsTo_univ _ _)
  have hUc:ContinuousOn U J₁:=A.symm.continuous.continuousOn.comp
    (J.contQ.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,mem_univ _⟩)) (mapsTo_univ _ _)
  have hSupport(z:ℂ):z∉PcExSupport P i→A z∉(if i.isNone then {z:ℂ|1/r<‖z‖} else {z|‖z‖<r}):=by
    cases i <;> exact fun h=>h
  let hS:PcExIsotopy G (PcExSupport P i):=
    {P:=S,Q:=U,contP:=hSc,contQ:=hUc,
     left:=fun t ht z=>by dsimp[S,U];rw[A.apply_symm_apply,J.left t ht,A.symm_apply_apply],
     right:=fun t ht z=>by dsimp[S,U];rw[A.apply_symm_apply,J.right t ht,A.symm_apply_apply],
     start:=fun z=>by dsimp[S];rw[J.start,A.symm_apply_apply],
     finish:=fun z=>by change A.symm (J.P (1,A z))=A.symm (T (A z));rw[J.finish],
     out:=fun t ht z hz=>by dsimp[S];rw[J.out t ht _ (hSupport z hz),A.symm_apply_apply]}
  refine ⟨G,b,hG,hS,?_,?_,?_⟩
  · intro t ht
    change A.symm (J.P (t,A (A.symm 1)))=A.symm (circleLoop k t)
    rw[A.apply_symm_apply,hRim t ht]
  · intro t ht
    change A.symm (J.P (t,A (A.symm 0)))=A.symm 0
    rw[A.apply_symm_apply,hZero t ht]
  · intro z hz
    change A.symm (T (A z))=z
    have he:T (A z)=A z:=by
      cases i with
      | none=>exact hLow _ hz
      | some j=>
        by_cases h:A z=0
        · rw[h,hT0]
        · exact hLow _ ⟨h,hz⟩
    rw[he,A.symm_apply_apply]

theorem actual_PcEx_all_physical_twists {ι:Type*}[Fintype ι]{r:ℝ}
    (P:RoundAtlas ι r)(hr:1<r)(k:Option ι→ℤ)
    (hQC:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P i) β):
    ∃T:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T b∧
      ∃J:PcExIsotopy T (⋃i,PcExSupport P i),
        (∀i t,t∈I₁→J.P (t,PcExRim P i)=(PcExCoord P i).symm (circleLoop (k i) t))∧
        (∀t∈I₁,∀i:ι,J.P (t,(P.B i).symm 0)=(P.B i).symm 0)∧
        (∀i z,z∈PcExClosedLow P i→T z=z):=by
  classical
  choose β hβ using hQC
  have hLocal(i:Option ι):∃T:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T b∧∃J:PcExIsotopy T (PcExSupport P i),
        (∀t∈I₁,J.P (t,PcExRim P i)=(PcExCoord P i).symm (circleLoop (k i) t))∧
        (∀t∈I₁,J.P (t,(PcExCoord P i).symm 0)=(PcExCoord P i).symm 0)∧
        (∀z∈PcExClosedLow P i,T z=z):=actual_PcEx_physical_twist_one P hr i (k i) (hβ i)
  choose S bS hS A hRim hZero hLow using hLocal
  obtain ⟨T,b,hT,hEq,hOut⟩:=actual_finite_disjoint_QC_option_assembly (PcExSupport P)
    (actual_PcEx_support_disjoint P) S bS hS (fun i z hz=>(A i).finish z ▸ (A i).out 1 (by simp) z hz)
  obtain ⟨J,hJ⟩:=actual_PcEx_finite_isotopy_assembly (PcExSupport P) (actual_PcEx_support_disjoint P) S A T hEq hOut
  have hInv:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  refine ⟨T,b,hT,J,?_,?_,?_⟩
  · intro i t ht
    have hi:PcExRim P i∈PcExSupport P i:=by
      cases i with
      | none=>change 1/r<‖P.A (P.A.symm 1)‖;simpa using hInv
      | some i=>change ‖P.B i ((P.B i).symm 1)‖<r;simpa using hr
    rw[hJ i t ht _ hi]
    exact hRim i t ht
  · intro t ht i
    have hi:(P.B i).symm 0∈PcExSupport P (some i):=by
      change ‖P.B i ((P.B i).symm 0)‖<r;simpa using zero_lt_one.trans hr
    rw[hJ (some i) t ht _ hi]
    exact hZero (some i) t ht
  · intro i z hz
    rw[hEq i (actual_PcEx_low_inside_support P hr i hz)]
    exact hLow i z hz

theorem actual_PcEx_circle_reverse_neg (k:ℤ):
    reversePath (circleLoop (-k))=circleLoop k:=by
  funext t
  unfold reversePath circleLoop
  push_cast
  rw[show (1-(t:ℂ))*(-(k:ℂ))*angularDeck=(t:ℂ)*(k:ℂ)*angularDeck+((-k:ℤ):ℂ)*angularDeck by push_cast;ring,
    exp_add,exp_int_deck,mul_one]

/-- Given the true common outer loop and each actual terminal
peripheral loop, the one genuine simultaneous QC twist sends
all piece paths to the prescribed exact fixed-end classes. -/
theorem actual_PcEx_cancel_all_peripheral_twists {ι:Type*}[Fintype ι]{r:ℝ}
    (P:RoundAtlas ι r)(hr:1<r)
    (hQC:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P i) β)
    (f g:ι→ℝ→ℂ)(a:ℝ→ℂ)(b:ι→ℝ→ℂ)
    (hF:∀i,FullPath (PcExPunctured P) (PcExRim P none) (PcExRim P (some i)) (f i))
    (hG:∀i,FullPath (PcExPunctured P) (PcExRim P none) (PcExRim P (some i)) (g i))
    (hA:FullPath (PcExActualPeripheral P none) (PcExRim P none) (PcExRim P none) a)
    (hB:∀i,FullPath (PcExActualPeripheral P (some i)) (PcExRim P (some i)) (PcExRim P (some i)) (b i))
    (hBefore:∀i,Lnd (PcExPunctured P) (f i) (join a (join (g i) (b i)))):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧
      (∀i z,z∈PcExClosedLow P i→T z=z)∧
      (∀i,Lnd (PcExPunctured P) (T∘f i) (g i)):=by
  classical
  let O:=PcExPunctured P
  have hPer:=actual_peripheral_in_punctured P hr
  obtain ⟨j,hj⟩:=actual_PcEx_physical_peripheral_integer (PcExCoord P none) true hA
  choose k hk using fun i=>actual_PcEx_physical_peripheral_integer (PcExCoord P (some i)) false (hB i)
  let w:Option ι→ℤ:=fun i=>i.elim j (fun i=>-k i)
  obtain ⟨T,β,hT,J,hJrim,hJmark,hJlow⟩:=actual_PcEx_all_physical_twists P hr w hQC
  refine ⟨T,β,hT,hJlow,?_⟩
  intro i
  let A:ℝ→ℂ:=(PcExCoord P none).symm∘circleLoop j
  let B:ℝ→ℂ:=(PcExCoord P (some i)).symm∘circleLoop (-k i)
  have hAClass:Lnd O a A:=hj.mono (hPer none)
  have hBClass:Lnd O (b i) (reversePath B):=by
    have H:reversePath B=(PcExCoord P (some i)).symm∘circleLoop (k i):=by
      funext t
      change (PcExCoord P (some i)).symm (reversePath (circleLoop (-k i)) t)=_
      rw[actual_PcEx_circle_reverse_neg]
      rfl
    rw[H];exact (hk i).mono (hPer (some i))
  have hAFull:FullPath O (PcExRim P none) (PcExRim P none) A:=by
    have Q:=actual_PcEx_circle_loop true j
    exact Q.compOn (PcExCoord P none).symm.continuous.continuousOn
      (fun z hz=>hPer none (by change PcExCoord P none ((PcExCoord P none).symm z)∈roundPeripheral true;simpa using hz))
  -- The canonical inner loop is a full path in the same punctured
  -- complement, regardless of its integer sign.
  have hBFull:FullPath O (PcExRim P (some i)) (PcExRim P (some i)) B:=by
    have Q:=actual_PcEx_circle_loop false (-k i)
    exact Q.compOn (PcExCoord P (some i)).symm.continuous.continuousOn
      (fun z hz=>hPer (some i) (by change PcExCoord P (some i) ((PcExCoord P (some i)).symm z)∈roundPeripheral false;simpa using hz))
  have hMid:= (hG i).refl_class.cat hBClass ((hG i).2.2.2.trans (hB i).2.2.1.symm)
  have hBefore':Lnd O (f i) (join A (join (g i) (reversePath B))):=
    (hBefore i).trans (hAClass.cat hMid (by rw[join_zero];exact hA.2.2.2.trans (hG i).2.2.1.symm))
  let H:ℝ×ℝ→ℂ:=fun z=>J.P (z.1,f i z.2)
  have hHc:ContinuousOn H (I₁×ˢI₁):=J.contP.comp
    (continuous_fst.continuousOn.prodMk ((hF i).1.comp continuous_snd.continuousOn (fun z hz=>hz.2)))
    (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hHm:MapsTo H (I₁×ˢI₁) O:=by
    intro z hz h
    obtain ⟨j,hj⟩:=h
    have he:f i z.2=(P.B j).symm 0:=J.inj _ hz.1 (hj.symm.trans (hJmark _ hz.1 j).symm)
    exact (hF i).2.1 hz.2 ⟨j,he.symm⟩
  have hAfter:=actual_PcEx_moving_full_arc_class hHc hHm
  have hAtrack(t:ℝ)(ht:t∈I₁):H (t,0)=A t:=by
    dsimp[H,A];rw[(hF i).2.2.1];exact hJrim none t ht
  have hBtrack(t:ℝ)(ht:t∈I₁):H (t,1)=B t:=by
    dsimp[H,B];rw[(hF i).2.2.2];exact hJrim (some i) t ht
  have hAfter':Lnd O (T∘f i) (join (reversePath A) (join (f i) B)):=by
    apply hAfter.congr
    · intro t ht;exact J.finish _
    · intro t ht
      by_cases ht':t≤1/2
      · simp only[ActualB13LandedPathClass.join,if_pos ht',reversePath]
        exact hAtrack _ ⟨by linarith,by linarith[ht.1]⟩
      · simp only[ActualB13LandedPathClass.join,if_neg ht',reversePath]
        by_cases h':2*t-1≤1/2
        · simp only[ActualB13LandedPathClass.join,if_pos h',H];exact J.start _
        · simp only[ActualB13LandedPathClass.join,if_neg h'];exact hBtrack _ ⟨by linarith,by linarith[ht.2]⟩
  exact actual_PcEx_cancel_peripheral_pair hAFull hBFull (hF i) (hG i) hBefore' hAfter'

end GeneralMultibrot.ActualB14PieceQc
