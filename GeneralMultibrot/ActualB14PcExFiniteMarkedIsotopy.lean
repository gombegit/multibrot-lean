/- Finite disjoint supported physical isotopies preserve the same
marked point labels. The actual inverse family yields a uniform
far anchor for the entire comparison deformation. -/
module
public import GeneralMultibrot.ActualB14PcExSupportedIsotopy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "J₁"=>Set.prod I₁ (univ:Set ℂ)
set_option maxHeartbeats 4000000

def PcExIsotopy.id:PcExIsotopy (Homeomorph.refl ℂ) ∅ where
  P:=Prod.snd
  Q:=Prod.snd
  contP:=continuous_snd.continuousOn
  contQ:=continuous_snd.continuousOn
  left:=fun _ _ _=>rfl
  right:=fun _ _ _=>rfl
  start:=fun _=>rfl
  finish:=fun _=>rfl
  out:=fun _ _ _ _=>rfl

def PcExIsotopy.comp {F G:ℂ≃ₜℂ}{U V:Set ℂ}
    (A:PcExIsotopy F U)(B:PcExIsotopy G V):
    PcExIsotopy (F.trans G) (U∪V) where
  P:=fun p=>B.P (p.1,A.P p)
  Q:=fun p=>A.Q (p.1,B.Q p)
  contP:=B.contP.comp (continuous_fst.continuousOn.prodMk A.contP) (fun p hp=>⟨hp.1,mem_univ _⟩)
  contQ:=A.contQ.comp (continuous_fst.continuousOn.prodMk B.contQ) (fun p hp=>⟨hp.1,mem_univ _⟩)
  left:=fun t ht z=>by rw[B.left t ht,A.left t ht]
  right:=fun t ht z=>by rw[A.right t ht,B.right t ht]
  start:=fun z=>by rw[A.start,B.start]
  finish:=fun z=>by change B.P (1,A.P (1,z))=G (F z);rw[A.finish,B.finish]
  out:=fun t ht z hz=>by
    rw[A.out t ht _ (fun h=>hz (Or.inl h)),B.out t ht _ (fun h=>hz (Or.inr h))]

def PcExIsotopy.widen {F:ℂ≃ₜℂ}{U V:Set ℂ}(A:PcExIsotopy F U)(h:U⊆V):PcExIsotopy F V where
  P:=A.P
  Q:=A.Q
  contP:=A.contP
  contQ:=A.contQ
  left:=A.left
  right:=A.right
  start:=A.start
  finish:=A.finish
  out:=fun t ht z hz=>A.out t ht z (fun hu=>hz (h hu))

theorem PcExIsotopy.maps_support {F:ℂ≃ₜℂ}{U:Set ℂ}(A:PcExIsotopy F U)
    {t:ℝ}(ht:t∈I₁):MapsTo (fun z=>A.P (t,z)) U U:=by
  intro z hz
  by_contra hn
  have he:=A.inj t ht (A.out t ht (A.P (t,z)) hn)
  exact hn (by simpa [he] using hz)

theorem actual_PcEx_finite_isotopy_assembly {ι:Type*}[Fintype ι]
    (U:ι→Set ℂ)(hDis:Pairwise (fun i j=>Disjoint (U i) (U j)))
    (F:ι→ℂ≃ₜℂ)(A:∀i,PcExIsotopy (F i) (U i))(S:ℂ≃ₜℂ)
    (hEq:∀i,EqOn S (F i) (U i))(hOut:∀z,z∉⋃i,U i→S z=z):
    ∃P:PcExIsotopy S (⋃i,U i),∀i,∀t∈I₁,∀z∈U i,P.P (t,z)=(A i).P (t,z):=by
  classical
  have hBuild(s:Finset ι):
      ∃G:ℂ≃ₜℂ,∃P:PcExIsotopy G (⋃i∈s,U i),
        ∀i∈s,∀t∈I₁,∀z∈U i,P.P (t,z)=(A i).P (t,z):=by
    induction s using Finset.induction_on with
    | empty=>
      exact ⟨Homeomorph.refl ℂ,by simpa using PcExIsotopy.id,by simp⟩
    | @insert i s hi ih=>
      obtain ⟨G,P,hP⟩:=ih
      let Q:=P.comp (A i)
      have hU:(⋃j∈s,U j)∪U i=⋃j∈insert i s,U j:=by rw[Finset.set_biUnion_insert,union_comm]
      let hQ:PcExIsotopy (G.trans (F i)) (⋃j∈insert i s,U j):=Q.widen (by rw[hU])
      refine ⟨G.trans (F i),hQ,?_⟩
      intro j hj t ht z hz
      change (A i).P (t,P.P (t,z))=(A j).P (t,z)
      rcases Finset.mem_insert.1 hj with he|hs
      · subst j
        have hOff:z∉⋃j∈s,U j:=by
          intro h
          obtain ⟨v,hv⟩:=mem_iUnion.1 h
          obtain ⟨hvs,hzv⟩:=mem_iUnion.1 hv
          exact disjoint_left.1 (hDis (fun hv=>hi (by simpa [hv] using hvs))) hz hzv
        rw[P.out t ht z hOff]
      · rw[hP j hs t ht z hz]
        have hV:(A j).P (t,z)∉U i:=fun h=>
          disjoint_left.1 (hDis (fun he=>hi (by simpa [he] using hs))) h ((A j).maps_support ht hz)
        exact (A i).out t ht _ hV
  obtain ⟨G,P,hP⟩:=hBuild Finset.univ
  let hP':PcExIsotopy G (⋃i,U i):=P.widen (by simp)
  have he:G=S:=by
    ext z
    by_cases hz:z∈⋃i,U i
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      calc G z=P.P (1,z):=(P.finish z).symm
           _=(A i).P (1,z):=hP i (Finset.mem_univ _) 1 (by simp) z hi
           _=F i z:=(A i).finish z
           _=S z:=(hEq i hi).symm
    · exact (P.finish z).symm.trans ((P.out 1 (by simp) z (by simpa using hz)).trans (hOut z hz).symm)
  subst G
  exact ⟨hP',fun i t ht z hz=>hP i (Finset.mem_univ _) t ht z hz⟩

theorem actual_PcEx_global_side_correction_isotopy {ι:Type*}[Fintype ι]{r:ℝ}
    (P:RoundAtlas ι r)(hr:1<r)
    (s:Option ι→ℂ≃ₜℂ)(S:ℂ≃ₜℂ)
    (hLocal:∀i z,z∉PcExSupport P i→s i z=z)
    (hFix:∀i:ι,s (some i) ((P.B i).symm 0)=(P.B i).symm 0)
    (hEq:∀i,EqOn S (s i) (PcExSupport P i))
    (hOut:∀z,z∉⋃i,PcExSupport P i→S z=z):
    ∃A:PcExIsotopy S (⋃i,PcExSupport P i),
      ∀t∈I₁,∀i:ι,A.P (t,(P.B i).symm 0)=(P.B i).symm 0:=by
  have hrp:0<r:=zero_lt_one.trans hr
  have hEach(i:Option ι):∃Q:PcExIsotopy (s i) (PcExSupport P i),
      i.isSome→∀t∈I₁,Q.P (t,(PcExCoord P i).symm 0)=(PcExCoord P i).symm 0:=by
    cases i with
    | none=>
      obtain ⟨Q⟩:=actual_PcEx_outer_isotopy P.A (s none) hrp
        (fun z hz=>hLocal none z (not_lt_of_ge hz))
      exact ⟨Q,by simp⟩
    | some i=>
      obtain ⟨Q,hQ⟩:=actual_PcEx_inner_isotopy (P.B i) (s (some i)) hrp
        (fun z hz=>hLocal (some i) z (not_lt_of_ge hz)) (hFix i)
      exact ⟨Q,fun _=>hQ⟩
  choose Q hQ using hEach
  obtain ⟨A,hA⟩:=actual_PcEx_finite_isotopy_assembly (PcExSupport P) (actual_PcEx_support_disjoint P)
    s Q S hEq hOut
  refine ⟨A,?_⟩
  intro t ht i
  have hz:(P.B i).symm 0∈PcExSupport P (some i):=by
    change ‖P.B i ((P.B i).symm 0)‖<r
    simpa using hrp
  rw[hA (some i) t ht _ hz]
  exact hQ (some i) (by simp) t ht

/-- Uniform properness of the moving global comparison follows
from the jointly continuous genuine inverse family, not from
pointwise properness of separately selected homeomorphisms. -/
theorem actual_PcEx_uniform_far_anchor
    (P Q:ℝ × ℂ→ℂ)(hQc:ContinuousOn Q J₁)
    (hInv:∀t∈I₁,∀z,Q (t,P (t,z))=z){K:Set ℂ}(hK:IsCompact K):
    ∃R:ℝ,0<R∧∀t∈I₁,∀z:ℂ,R≤‖z‖→P (t,z)∉K:=by
  have hc:IsCompact (I₁×ˢK):=isCompact_Icc.prod hK
  have hi:IsCompact (Q '' (I₁×ˢK)):=hc.image_of_continuousOn (hQc.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨R,hR⟩:=hi.isBounded.subset_ball (0:ℂ)
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht z hz hp
  have he:z∈Q '' (I₁×ˢK):=⟨(t,P (t,z)),⟨ht,hp⟩,hInv t ht z⟩
  exact not_lt_of_ge ((le_max_right 1 R).trans hz) (mem_ball_zero_iff.1 (hR he))

/-- Isotopy of G=TFS to F rel exactly the selected finite
physical marked points, with inverse and uniform far anchor. -/
theorem actual_PcEx_comparison_marked_isotopy {ι:Type*}
    (F S T G:ℂ≃ₜℂ){U V:Set ℂ}(A:PcExIsotopy S U)(B:PcExIsotopy T V)
    (hG:∀z,G z=T (F (S z)))(m n:ι→ℂ)
    (hF:∀i,F (m i)=n i)
    (hA:∀t∈I₁,∀i,A.P (t,m i)=m i)
    (hB:∀t∈I₁,∀i,B.P (t,n i)=n i):
    ∃P Q:ℝ × ℂ→ℂ,ContinuousOn P J₁∧ContinuousOn Q J₁∧
      (∀t∈I₁,∀z,Q (t,P (t,z))=z)∧
      (∀t∈I₁,∀z,P (t,Q (t,z))=z)∧
      (∀z,P (0,z)=F z)∧(∀z,P (1,z)=G z)∧
      (∀t∈I₁,∀i,P (t,m i)=n i)∧
      ∀K:Set ℂ,IsCompact K→∃R>0,∀t∈I₁,∀z:ℂ,R≤‖z‖→P (t,z)∉K:=by
  let P:ℝ × ℂ→ℂ:=fun p=>B.P (p.1,F (A.P p))
  let Q:ℝ × ℂ→ℂ:=fun p=>A.Q (p.1,F.symm (B.Q p))
  have hPc:ContinuousOn P J₁:=B.contP.comp
    (continuous_fst.continuousOn.prodMk (F.continuous.continuousOn.comp A.contP (mapsTo_univ _ _)))
    (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hQc:ContinuousOn Q J₁:=A.contQ.comp
    (continuous_fst.continuousOn.prodMk (F.symm.continuous.continuousOn.comp B.contQ (mapsTo_univ _ _)))
    (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hL:∀t∈I₁,∀z,Q (t,P (t,z))=z:=by
    intro t ht z;dsimp[P,Q];rw[B.left t ht,F.symm_apply_apply,A.left t ht]
  have hR:∀t∈I₁,∀z,P (t,Q (t,z))=z:=by
    intro t ht z;dsimp[P,Q];rw[A.right t ht,F.apply_symm_apply,B.right t ht]
  refine ⟨P,Q,hPc,hQc,hL,hR,?_,?_,?_,fun K hK=>actual_PcEx_uniform_far_anchor P Q hQc hL hK⟩
  · intro z;dsimp[P];rw[A.start,B.start]
  · intro z;dsimp[P];rw[A.finish,B.finish,hG]
  · intro t ht i;dsimp[P];rw[hA t ht,hF,hB t ht]

end GeneralMultibrot.ActualB14PieceQc
