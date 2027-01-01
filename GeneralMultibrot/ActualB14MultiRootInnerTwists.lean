/-  Genuine simultaneous local twists on finite disjoint root
collars; the whole ambient isotopy fixes all root centers. -/
module
public import GeneralMultibrot.ActualB14PcExPhysicalTwistFamily
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4500000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "J₁"=>Set.prod I₁ (univ:Set ℂ)

theorem actual_root_inner_twist_one (A:ℂ≃ₜℂ){r:ℝ}(hr:1<r)(k:ℤ)
    {βA:NoWanderingDomains.BeltramiCoeff}(hA:NoWanderingDomains.IsQCAnalytic A βA):
    ∃G:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G b∧
      ∃J:PcExIsotopy G {z:ℂ|‖A z‖<r},
        (∀t∈I₁,J.P (t,A.symm 1)=A.symm (circleLoop k t))∧
        (∀t∈I₁,J.P (t,A.symm 0)=A.symm 0)∧
        ∀z,‖A z‖≤1→G z=z:=by
  obtain ⟨T,β,hT,J,hRim,hZero,hLow,hT0⟩:=actual_PcEx_round_twist false hr k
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
  let hS:PcExIsotopy G {z:ℂ|‖A z‖<r}:=
    {P:=S,Q:=U,contP:=hSc,contQ:=hUc,
     left:=fun t ht z=>by dsimp[S,U];rw[A.apply_symm_apply,J.left t ht,A.symm_apply_apply],
     right:=fun t ht z=>by dsimp[S,U];rw[A.apply_symm_apply,J.right t ht,A.symm_apply_apply],
     start:=fun z=>by dsimp[S];rw[J.start,A.symm_apply_apply],
     finish:=fun z=>by change A.symm (J.P (1,A z))=A.symm (T (A z));rw[J.finish],
     out:=fun t ht z hz=>by dsimp[S];rw[J.out t ht _ hz,A.symm_apply_apply]}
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
      by_cases h:A z=0
      · rw[h,hT0]
      · exact hLow _ ⟨h,hz⟩
    rw[he,A.symm_apply_apply]

theorem actual_root_all_inner_twists {ι:Type*}[Fintype ι]{r:ℝ}
    (A:ι→ℂ≃ₜℂ)(hr:1<r)(k:ι→ℤ)
    (hDis:Pairwise fun i j=>Disjoint {z:ℂ|‖A i z‖<r} {z:ℂ|‖A j z‖<r})
    (hQC:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (A i) β):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic T β∧
      ∃J:PcExIsotopy T (⋃i,{z:ℂ|‖A i z‖<r}),
        (∀i t,t∈I₁→J.P (t,(A i).symm 1)=(A i).symm (circleLoop (k i) t))∧
        (∀i t,t∈I₁→J.P (t,(A i).symm 0)=(A i).symm 0)∧
        ∀i z,‖A i z‖≤1→T z=z:=by
  classical
  choose β hβ using hQC
  let U:=fun i=>{z:ℂ|‖A i z‖<r}
  choose T b hT J hRim hZero hLow using fun i=>actual_root_inner_twist_one (A i) hr (k i) (hβ i)
  obtain ⟨G,bG,hG,hEq,hOut⟩:=actual_finite_disjoint_QC_option_assembly U hDis T b hT
    (fun i z hz=>(J i).finish z ▸ (J i).out 1 (by simp) z hz)
  obtain ⟨I,hI⟩:=actual_PcEx_finite_isotopy_assembly U hDis T J G hEq hOut
  refine ⟨G,bG,hG,I,?_,?_,?_⟩
  · intro i t ht
    have h:(A i).symm 1∈U i:=by change ‖A i ((A i).symm 1)‖<r;simpa using hr
    rw[hI i t ht _ h,hRim i t ht]
  · intro i t ht
    have h:(A i).symm 0∈U i:=by change ‖A i ((A i).symm 0)‖<r;simpa using zero_lt_one.trans hr
    rw[hI i t ht _ h,hZero i t ht]
  · intro i z hz
    rw[hEq i (hz.trans_lt hr),hLow i z hz]

end GeneralMultibrot.ActualB14PieceQc
