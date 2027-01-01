/-  Calibrate all root access classes by genuine local peripheral
loops in one finite punctured plane, never by abelian winding data. -/
module
public import GeneralMultibrot.ActualB14MultiRootInnerTwists
public import GeneralMultibrot.ActualB14MultiRootExteriorRetraction
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_left_constant_join {O:Set ℂ}{f:ℝ→ℂ}{a b:ℂ}
    (F:FullPath O a b f):Lnd O (join (fun _=>a) f) f:=by
  let u:ℝ→ℝ:=fun t=>max 0 (2*t-1)
  have hu:Continuous u:=by dsimp[u];fun_prop
  have hum:MapsTo u I₁ I₁:=fun t ht=>⟨le_max_left _ _,max_le zero_le_one (by linarith[ht.2])⟩
  have humn:MapsTo u I₀ I₀:=fun t ht=>⟨le_max_left _ _,max_lt (by norm_num) (by linarith[ht.2])⟩
  have h:=Lnd.reparam F.1 (F.2.1.mono_left landed_sub) hu.continuousOn continuous_id.continuousOn
    hum (fun _=>id) humn (fun _=>id) (by norm_num[u]) (by norm_num[u])
  apply h.congr
  · intro t ht
    change f (u t)=join (fun _=>a) f t
    by_cases h:t≤1/2
    · rw[join,if_pos h,show u t=0 by dsimp[u];apply max_eq_left;linarith,F.2.2.1]
    · rw[join,if_neg h,show u t=2*t-1 by dsimp[u];apply max_eq_right;linarith]
  · intro t ht;rfl

theorem actual_multi_root_calibrate_peripherals {ι:Type*}[Fintype ι]{r:ℝ}
    (χ:ι→ℂ≃ₜℂ)(hr:1<r)
    (hDis:Pairwise fun i j=>Disjoint {z:ℂ|‖χ i z‖<r} {z:ℂ|‖χ j z‖<r})
    (hQC:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (χ i) β)
    (o:ι→ℂ)(hFar:∀i j,r≤‖χ j (o i)‖)
    (f g b:ι→ℝ→ℂ)
    (F:∀i,FullPath (range (fun j=>(χ j).symm 0))ᶜ (o i) ((χ i).symm 1) (f i))
    (G:∀i,FullPath (range (fun j=>(χ j).symm 0))ᶜ (o i) ((χ i).symm 1) (g i))
    (B:∀i,FullPath ((χ i)⁻¹'roundPeripheral false) ((χ i).symm 1) ((χ i).symm 1) (b i))
    (hBefore:∀i,Lnd (range (fun j=>(χ j).symm 0))ᶜ (f i) (join (g i) (b i))):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic T β∧
      (∀i z,‖χ i z‖≤1→T z=z)∧
      (∀z,(∀i,r≤‖χ i z‖)→T z=z)∧
      (∀i,Lnd (range (fun j=>(χ j).symm 0))ᶜ (T∘f i) (g i))∧
      ∃I:PcExIsotopy T (⋃i,{z:ℂ|‖χ i z‖<r}),
        ∀i t,t∈I₁→I.P (t,(χ i).symm 0)=(χ i).symm 0:=by
  classical
  let O:=(range (fun j=>(χ j).symm 0))ᶜ
  have hPer(i:ι):(χ i)⁻¹'roundPeripheral false⊆O:=by
    intro z hz
    change χ i z≠0∧‖χ i z‖≤1 at hz
    rintro ⟨j,hj⟩
    by_cases e:j=i
    · subst j;exact hz.1 (by rw[←hj,(χ i).apply_symm_apply])
    · have hjU:‖χ j z‖<r:=by rw[←hj,(χ j).apply_symm_apply,norm_zero];exact zero_lt_one.trans hr
      exact disjoint_left.1 (hDis e) hjU (hz.2.trans_lt hr)
  choose k hk using fun i=>actual_PcEx_physical_peripheral_integer (χ i) false (B i)
  obtain ⟨T,β,hT,I,hRim,hMark,hLow⟩:=actual_root_all_inner_twists χ hr (fun i=>-k i) hDis hQC
  have hOut(z:ℂ)(hz:∀i,r≤‖χ i z‖):T z=z:=by
    rw[←I.finish];exact I.out 1 oI z (fun he=>by obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact not_lt_of_ge (hz i) hi)
  refine ⟨T,β,hT,hLow,hOut,?_,I,hMark⟩
  intro i
  let c:=fun t:ℝ=>o i
  let m:ℝ→ℂ:=(χ i).symm∘circleLoop (-k i)
  have cFull:FullPath O (o i) (o i) c:=⟨continuous_const.continuousOn,fun _ _=>by change o i∈O;rw [←(F i).2.2.1];exact (F i).2.1 zI,rfl,rfl⟩
  have mFull:FullPath O ((χ i).symm 1) ((χ i).symm 1) m:=
    (actual_PcEx_circle_loop false (-k i)).compOn (χ i).symm.continuous.continuousOn
      (fun z hz=>hPer i (by change χ i ((χ i).symm z)∈roundPeripheral false;simpa using hz))
  have hRev:Lnd O (b i) (reversePath m):=by
    have e:reversePath m=(χ i).symm∘circleLoop (k i):=by funext t;exact congrArg ((χ i).symm) (congrFun (actual_PcEx_circle_reverse_neg (k i)) t)
    rw[e];exact (hk i).mono (hPer i)
  have hBefore':Lnd O (f i) (join c (join (g i) (reversePath m))):=
    ((hBefore i).trans ((G i).refl_class.cat hRev ((G i).2.2.2.trans (B i).2.2.1.symm))).trans
      (actual_left_constant_join ((G i).cat mFull.reverse)).symm
  let H:ℝ×ℝ→ℂ:=fun z=>I.P (z.1,f i z.2)
  have hHc:ContinuousOn H (I₁×ˢI₁):=I.contP.comp
    (continuousOn_fst.prodMk ((F i).1.comp continuous_snd.continuousOn (fun z hz=>hz.2)))
    (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hHm:MapsTo H (I₁×ˢI₁) O:=by
    rintro z hz ⟨j,hj⟩
    have he:f i z.2=(χ j).symm 0:=I.inj _ hz.1 (hj.symm.trans (hMark j _ hz.1).symm)
    exact (F i).2.1 hz.2 ⟨j,he.symm⟩
  have hAfter:=actual_PcEx_moving_full_arc_class hHc hHm
  have hTrack(t:ℝ)(ht:t∈I₁):H (t,0)=c t:=by
    dsimp[H,c];rw[(F i).2.2.1]
    exact I.out t ht _ (fun he=>by obtain ⟨j,hj⟩:=mem_iUnion.1 he;exact not_lt_of_ge (hFar i j) hj)
  have hEndTrack(t:ℝ)(ht:t∈I₁):H (t,1)=m t:=by dsimp[H,m];rw[(F i).2.2.2];exact hRim i t ht
  have hAfter':Lnd O (T∘f i) (join (reversePath c) (join (f i) m)):=by
    apply hAfter.congr
    · intro t ht;exact I.finish _
    · intro t ht
      by_cases ht':t≤1/2
      · simp only[join,if_pos ht',reversePath];exact hTrack _ ⟨by linarith,by linarith[ht.1]⟩
      · simp only[join,if_neg ht',reversePath]
        by_cases h':2*t-1≤1/2
        · simp only[join,if_pos h',H];exact I.start _
        · simp only[join,if_neg h'];exact hEndTrack _ ⟨by linarith,by linarith[ht.2]⟩
  exact actual_PcEx_cancel_peripheral_pair cFull mFull (F i) (G i) hBefore' hAfter'

end GeneralMultibrot.ActualB14PieceQc
